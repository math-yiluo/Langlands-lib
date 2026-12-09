import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzHeckeTraceReduction

/-! # Local spherical functions at a split level

Let `J ⊆ G(𝔸_f)` be a level that splits as `J = L_p × K^{p₀}` under
`G(𝔸_f) ≃ G(ℚ_{p₀}) × G(𝔸_f^{p₀})`. This module shows:

* `KottwitzUnramified.globalizeHecke`: a function `a ∈ R[G(ℚ_{p₀})/L_p]^{L_p}` gives the
  element of the Hecke algebra of `J` supported on the image of `G(ℚ_{p₀})/L_p` in
  `G(𝔸_f)/J`, and it acts on `J`-fixed vectors as `a` acts through the local inclusion
  (`heckeAct_globalizeHecke`, and `globalizeRational_smul` for rational spherical functions),
  compatibly with coefficient change (`changeCoefficientRing_globalizeRational`).
* `KottwitzUnramified.splitLocalHeckeAction_eq_smul`: if `π_f ≅ π_{p₀} ⊗ π^{p₀}` is admissible,
  irreducible over an algebraically closed field `k` of characteristic zero, has a nonzero
  `J`-fixed vector, and the Hecke algebra of `L_p` over `k` is commutative, then `π_{p₀}^{L_p}`
  is a line and a spherical function `f` acts on `π_f^J` by the scalar `tr(f | π_{p₀}^{L_p})`.

See `KottwitzSplitLevelHecke.md`.
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.Shimura.KottwitzUnramified

open Langlands.Global
open Langlands.Shimura.LevelHecke
open Langlands.Induction (permutation)

/-! ## Contraction against a linear form on the right factor -/

section Contraction

variable {K Vp Va : Type*} [Field K] [AddCommGroup Vp] [Module K Vp] [AddCommGroup Va]
  [Module K Va]

/-- The contraction `V_p ⊗ V_a → V_p`, `u ⊗ y ↦ φ(y) u`, against a linear form `φ` on `V_a`. -/
def rightContract (φ : Va →ₗ[K] K) : Vp ⊗[K] Va →ₗ[K] Vp :=
  (TensorProduct.rid K Vp).toLinearMap ∘ₗ φ.lTensor Vp

@[simp] theorem rightContract_tmul (φ : Va →ₗ[K] K) (u : Vp) (y : Va) :
    rightContract φ (u ⊗ₜ[K] y) = φ y • u := by
  rw [rightContract, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul]

theorem rightContract_rTensor (φ : Va →ₗ[K] K) (T : Vp →ₗ[K] Vp) (t : Vp ⊗[K] Va) :
    rightContract φ (T.rTensor Va t) = T (rightContract φ t) := by
  induction t using TensorProduct.inductionOn with
  | tmul u y => rw [LinearMap.rTensor_tmul, rightContract_tmul, rightContract_tmul, map_smul]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

/-- A tensor whose contractions against all linear forms vanish is zero. -/
theorem eq_zero_of_forall_rightContract {t : Vp ⊗[K] Va}
    (h : ∀ φ : Va →ₗ[K] K, rightContract φ t = 0) : t = 0 := by
  let b := Module.Free.chooseBasis K Va
  have hcoord : ∀ (s : Vp ⊗[K] Va) i,
      TensorProduct.equivFinsuppOfBasisRight b s i = rightContract (b.coord i) s := by
    intro s i
    induction s using TensorProduct.inductionOn with
    | tmul u y =>
      rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, rightContract_tmul,
        Module.Basis.coord_apply]
    | add s s' hs hs' => rw [map_add, Finsupp.add_apply, hs, hs', map_add]
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  rw [map_zero]
  ext i
  rw [hcoord, h, Finsupp.zero_apply]

theorem ext_rightContract {s t : Vp ⊗[K] Va}
    (h : ∀ φ : Va →ₗ[K] K, rightContract φ s = rightContract φ t) : s = t :=
  sub_eq_zero.mp (eq_zero_of_forall_rightContract fun φ => by rw [map_sub, h, sub_self])

end Contraction

/-! ## Local spherical functions as global Hecke operators -/

section Globalize

variable {p₀ : ℕ} [Fact p₀.Prime]
variable {A : Type} [Ring A] [Algebra ℚ A] {τ : AlgebraInvolution ℚ A} [Module.Finite ℚ A]
variable {J : Subgroup τ.FiniteAdelicPoints}
  {Lp : Subgroup (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)))}
  {Kaway : Subgroup (τ.PrimeToPoints p₀)}
  (hsplit : J.map (τ.finiteAdelicPointsSplit p₀
      (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
    (Lp.comap (τ.dividingLocalMap p₀
      ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)

/-- The map `G(ℚ_{p₀})/L_p → G(𝔸_f)/J`, `x L_p ↦ x J`, induced by the local inclusion. -/
def localCosetMap :
    τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)) ⧸ Lp → τ.FiniteAdelicPoints ⧸ J :=
  Quotient.map' (localInclusion p₀ τ) fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    rw [← map_inv, ← map_mul]
    exact localInclusion_mem hsplit hab

theorem localCosetMap_mk (x : τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀))) :
    localCosetMap hsplit (x : τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)) ⧸ Lp) =
      ((localInclusion p₀ τ x : τ.FiniteAdelicPoints) : τ.FiniteAdelicPoints ⧸ J) :=
  rfl

/-- An element `k ∈ J` moves the image of `x L_p` as its `p₀`-component moves `x L_p`. -/
theorem smul_localCosetMap {k : τ.FiniteAdelicPoints} (hk : k ∈ J)
    (q : τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)) ⧸ Lp) :
    k • localCosetMap hsplit q = localCosetMap hsplit ((localSplit p₀ τ k).1 • q) := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    change ((k * localInclusion p₀ τ x : τ.FiniteAdelicPoints) : τ.FiniteAdelicPoints ⧸ J) =
      ((localInclusion p₀ τ ((localSplit p₀ τ k).1 * x) : τ.FiniteAdelicPoints) :
        τ.FiniteAdelicPoints ⧸ J)
    rw [map_mul]
    have hk' := localInclusion_mul_awayInclusion_localSplit p₀ τ k
    have hcomm : awayInclusion p₀ τ (localSplit p₀ τ k).2 * localInclusion p₀ τ x =
        localInclusion p₀ τ x * awayInclusion p₀ τ (localSplit p₀ τ k).2 := by
      rw [awayInclusion_mul_localInclusion, localInclusion_mul_awayInclusion]
    calc ((k * localInclusion p₀ τ x : τ.FiniteAdelicPoints) : τ.FiniteAdelicPoints ⧸ J)
        = ((localInclusion p₀ τ (localSplit p₀ τ k).1 * localInclusion p₀ τ x *
            awayInclusion p₀ τ (localSplit p₀ τ k).2 : τ.FiniteAdelicPoints) :
              τ.FiniteAdelicPoints ⧸ J) := by
          rw [mul_assoc, ← hcomm, ← mul_assoc, hk']
      _ = _ := QuotientGroup.mk_mul_of_mem _
          (awayInclusion_mem hsplit (localSplit_snd_mem hsplit hk))

variable (R : Type*) [Field R]

/-- The element of the Hecke algebra of `J` attached to `a ∈ R[G(ℚ_{p₀})/L_p]^{L_p}`: the
push-forward of `a` along `G(ℚ_{p₀})/L_p → G(𝔸_f)/J`. -/
def globalizeHecke (a : HeckeSpace R Lp Lp) : LevelHeckeAlgebra R J :=
  ⟨Finsupp.mapDomain (localCosetMap hsplit)
      (a : τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)) ⧸ Lp →₀ R), fun k => by
    have ha := a.property ⟨_, localSplit_fst_mem hsplit k.2⟩
    change Finsupp.mapDomain ((localSplit p₀ τ k).1 • ·)
      (a : τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)) ⧸ Lp →₀ R) = a at ha
    change Finsupp.mapDomain ((k : τ.FiniteAdelicPoints) • ·)
      (Finsupp.mapDomain (localCosetMap hsplit)
        (a : τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)) ⧸ Lp →₀ R)) = _
    have hfun : ((k : τ.FiniteAdelicPoints) • ·) ∘ localCosetMap hsplit =
        localCosetMap hsplit ∘ ((localSplit p₀ τ k).1 • ·) :=
      funext fun q => smul_localCosetMap hsplit k.2 q
    rw [← Finsupp.mapDomain_comp, hfun, Finsupp.mapDomain_comp, ha]⟩

theorem globalizeHecke_coe (a : HeckeSpace R Lp Lp) :
    (globalizeHecke hsplit R a).1 =
      Finsupp.mapDomain (localCosetMap hsplit)
        (a : τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)) ⧸ Lp →₀ R) :=
  rfl

variable {R} {V : Type*} [AddCommGroup V] [Module R V] (ρ : Representation R τ.FiniteAdelicPoints V)

/-- On `J`-fixed vectors, the global element acts as `a` acts through the local inclusion. -/
theorem heckeAct_globalizeHecke (a : HeckeSpace R Lp Lp) (v : fixedVectors ρ J) :
    (heckeAct ρ J J (globalizeHecke hsplit R a) v : V) =
      heckeAct (ρ.comp (localInclusion p₀ τ)) Lp Lp a
        (Submodule.inclusion (fixedVectors_le_localInclusion ρ hsplit) v) := by
  have h1 : (heckeAct ρ J J (globalizeHecke hsplit R a) v : V) =
      frobenius ρ v (Finsupp.mapDomain (localCosetMap hsplit)
        (a : τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)) ⧸ Lp →₀ R)) := rfl
  rw [h1, heckeAct_coe, frobenius_apply, frobenius_apply, Finsupp.linearCombination_mapDomain]
  congr 2
  funext q
  induction q using QuotientGroup.induction_on with
  | H x => rfl

end Globalize

/-! ## Rational spherical functions -/

section Rational

variable {p₀ : ℕ} [Fact p₀.Prime]
variable {A : Type} [Ring A] [Algebra ℚ A] {τ : AlgebraInvolution ℚ A} [Module.Finite ℚ A]
variable {J : Subgroup τ.FiniteAdelicPoints}
  {Lp : Subgroup (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)))}
  {Kaway : Subgroup (τ.PrimeToPoints p₀)}
  (hsplit : J.map (τ.finiteAdelicPointsSplit p₀
      (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
    (Lp.comap (τ.dividingLocalMap p₀
      ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)

/-- A spherical function `f ∈ H(G(ℚ_{p₀}), L_p)` with rational values, as an element of the
Hecke algebra of `J` over a field `R` of characteristic zero. -/
abbrev globalizeRational (R : Type*) [Field R] [CharZero R] (f : LevelHeckeAlgebra ℚ Lp) :
    LevelHeckeAlgebra R J :=
  globalizeHecke hsplit R (KottwitzLocal.rationalHeckeCoefficients f)

/-- The global element of `f` acts on `J`-fixed vectors as `splitLocalHeckeAction`. -/
theorem globalizeRational_smul {R : Type*} [Field R] [CharZero R] {V : Type*} [AddCommGroup V]
    [Module R V] (ρ : Representation R τ.FiniteAdelicPoints V) (f : LevelHeckeAlgebra ℚ Lp)
    (v : fixedVectors ρ J) :
    globalizeRational hsplit R f • v = splitLocalHeckeAction ρ hsplit f v := by
  apply Subtype.ext
  rw [LevelHeckeAlgebra.smul_def, heckeAct_globalizeHecke, splitLocalHeckeAction_coe]
  rfl

/-- Changing coefficients from `R` to an extension `M` sends the global element of `f` over `R`
to the one over `M`. -/
theorem changeCoefficientRing_globalizeRational {R M : Type*} [Field R] [CharZero R] [Field M]
    [CharZero M] [Algebra R M] (f : LevelHeckeAlgebra ℚ Lp) :
    changeCoefficientRing J (algebraMap R M) (globalizeRational hsplit R f) =
      globalizeRational hsplit M f := by
  apply Subtype.ext
  apply Finsupp.ext
  intro q
  change algebraMap R M ((Finsupp.mapDomain (localCosetMap hsplit)
      (Finsupp.mapRange (algebraMap ℚ R) (map_zero _) (f.1 : _ →₀ ℚ))) q) =
    (Finsupp.mapDomain (localCosetMap hsplit)
      (Finsupp.mapRange (algebraMap ℚ M) (map_zero _) (f.1 : _ →₀ ℚ))) q
  rw [Finsupp.mapDomain_mapRange _ _ _ _ (map_add _), Finsupp.mapDomain_mapRange _ _ _ _ (map_add _),
    Finsupp.mapRange_apply, Finsupp.mapRange_apply, eq_ratCast, eq_ratCast, map_ratCast]

end Rational

/-! ## The spherical line of a factorization -/

section Spherical

variable {p₀ : ℕ} [Fact p₀.Prime]
variable {A : Type} [Ring A] [Algebra ℚ A] {τ : AlgebraInvolution ℚ A} [Module.Finite ℚ A]
variable {K : Type} [Field K] [CharZero K]
  {V : Type} [AddCommGroup V] [Module K V] {πf : Representation K τ.FiniteAdelicPoints V}
  {Vp : Type} [AddCommGroup Vp] [Module K Vp]
  {πp : Representation K (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀))) Vp}
  {Va : Type} [AddCommGroup Va] [Module K Va] {πa : Representation K (τ.PrimeToPoints p₀) Va}
  (e : πf.Equiv (Representation.tprod
    (πp.comp (τ.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
    (πa.comp ((MonoidHom.snd _ _).comp
      (τ.finiteAdelicPointsSplit p₀ (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom))))

omit [CharZero K] in
/-- The factorization in the coordinates `G(𝔸_f) ≃ G(ℚ_{p₀}) × G(𝔸_f^{p₀})`. -/
theorem equiv_apply (g : τ.FiniteAdelicPoints) (v : V) :
    e (πf g v) =
      TensorProduct.map (πp (localSplit p₀ τ g).1) (πa (localSplit p₀ τ g).2) (e v) := by
  have h := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v
  rw [Representation.Equiv.coe_toIntertwiningMap, Representation.tprod_apply] at h
  rw [h, localSplit_apply_fst]
  rfl

omit [CharZero K] in
theorem equiv_localInclusion (x : τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀))) (v : V) :
    e (πf (localInclusion p₀ τ x) v) = (πp x).rTensor Va (e v) := by
  rw [equiv_apply, localInclusion_apply, ContinuousMulEquiv.apply_symm_apply, map_one]
  rfl

omit [CharZero K] in
theorem equiv_awayInclusion (y : τ.PrimeToPoints p₀) (v : V) :
    e (πf (awayInclusion p₀ τ y) v) = (πa y).lTensor Vp (e v) := by
  rw [equiv_apply, awayInclusion_apply, ContinuousMulEquiv.apply_symm_apply, map_one]
  rfl

variable {J : CompactOpenLevel τ.FiniteAdelicPoints}
  {Lp : Subgroup (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)))}
  {Kaway : Subgroup (τ.PrimeToPoints p₀)}
  (hsplit : J.subgroup.map (τ.finiteAdelicPointsSplit p₀
      (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
    (Lp.comap (τ.dividingLocalMap p₀
      ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)

omit [CharZero K] in
include hsplit in
/-- A contraction of the image of a `J`-fixed vector is fixed by `L_p`. -/
theorem rightContract_mem_fixedVectors (φ : Va →ₗ[K] K) {v : V}
    (hv : v ∈ fixedVectors πf J.subgroup) : rightContract φ (e v) ∈ fixedVectors πp Lp := by
  refine (Representation.mem_invariants _ _).2 fun l => ?_
  have hl : πf (localInclusion p₀ τ l) v = v :=
    (Representation.mem_invariants _ _).1 hv ⟨_, localInclusion_mem hsplit l.2⟩
  change πp l (rightContract φ (e v)) = rightContract φ (e v)
  rw [← rightContract_rTensor, ← equiv_localInclusion e, hl]

/-- The contractions of `f` acting on a `J`-fixed vector are the local spherical action of `f`
on the contractions. -/
theorem rightContract_splitLocalHeckeAction (φ : Va →ₗ[K] K) (f : LevelHeckeAlgebra ℚ Lp)
    (v : fixedVectors πf J.subgroup) :
    rightContract φ (e (splitLocalHeckeAction πf hsplit f v : V)) =
      (KottwitzLocal.sphericalHeckeAction πp f
        ⟨rightContract φ (e v), rightContract_mem_fixedVectors e hsplit φ v.2⟩ : Vp) := by
  rw [splitLocalHeckeAction_coe, KottwitzLocal.sphericalHeckeAction,
    KottwitzLocal.sphericalHeckeAction, heckeAct_apply, heckeAct_apply, map_finsuppSum,
    map_finsuppSum]
  refine Finsupp.sum_congr fun q _ => ?_
  rw [map_smul, map_smul, MonoidHom.comp_apply, Submodule.coe_inclusion, equiv_localInclusion,
    rightContract_rTensor]

omit [CharZero K] in
include e hsplit in
/-- **The spherical line.** Let `π_f ≅ π_{p₀} ⊗ π^{p₀}` be admissible and irreducible over an
algebraically closed field `k` of characteristic zero, and let the Hecke algebra of `L_p` over `k`
be commutative. If `u₀ ∈ π_{p₀}^{L_p}` is nonzero and `V_a ≠ 0`, then `π_{p₀}^{L_p} = K u₀`.

The vectors of `π_f` fixed by `L_p × 1` lie in the `G(𝔸_f^{p₀})`-stable subspace `u₀ ⊗ V_a`
(`HeckeFactorization.firstFixed_le_descent`). -/
theorem exists_smul_eq_of_mem_fixedVectors (k : Type) [Field k] [Algebra K k] [CharZero k]
    [IsAlgClosed k] (hcomm : ∀ a b : LevelHeckeAlgebra k Lp, a * b = b * a)
    (hadm : IsAdmissible πf)
    (hirr : Representation.IsIrreducible ((Module.End.baseChangeHom K k V).toMonoidHom.comp πf))
    {u₀ : Vp} (hu₀fix : u₀ ∈ fixedVectors πp Lp) (hu₀ : u₀ ≠ 0) (φ : Va →ₗ[K] K) {y : Va}
    (hy : φ y = 1) {w : Vp} (hw : w ∈ fixedVectors πp Lp) : ∃ c : K, c • u₀ = w := by
  have hinj : ∀ a b : V, e a = e b → a = b := fun a b h => e.injective h
  have hirr' := HeckeFactorization.eq_top_of_isIrreducible
    ((Module.End.baseChangeHom K k V).toMonoidHom.comp πf)
  have hΦ : ∀ g, (localSplit p₀ τ).symm (localSplit p₀ τ g) = g :=
    (localSplit p₀ τ).symm_apply_apply
  have hadmρ : IsAdmissible (πf.comp (localSplit p₀ τ).symm.toMonoidHom) :=
    isAdmissible_comp_continuousMulEquiv πf (localSplit p₀ τ).symm hadm
  have hirrρ : ∀ S : Submodule k (k ⊗[K] V), S ≠ ⊥ →
      (∀ g, ∀ t ∈ S, HeckeFactorization.extendScalars (k := k)
        (πf.comp (localSplit p₀ τ).symm.toMonoidHom) g t ∈ S) → S = ⊤ := by
    intro S hS0 hst
    refine hirr' S hS0 fun g t ht => ?_
    have h := hst (localSplit p₀ τ g) t ht
    change (πf ((localSplit p₀ τ).symm (localSplit p₀ τ g))).baseChange k t ∈ S at h
    rw [hΦ] at h
    exact h
  have hρ₂ : ∀ (g : τ.PrimeToPoints p₀) (x : V),
      (πf.comp (localSplit p₀ τ).symm.toMonoidHom) (1, g) x = πf (awayInclusion p₀ τ g) x :=
    fun _ _ => rfl
  -- a tensor `u ⊗ y'` with `u ∈ π_{p₀}^{L_p}` comes from a vector fixed by `L_p × 1`
  have hfixed : ∀ {u : Vp}, u ∈ fixedVectors πp Lp → ∀ (y' : Va) (x : V), e x = u ⊗ₜ[K] y' →
      x ∈ HeckeFactorization.firstFixed (πf.comp (localSplit p₀ τ).symm.toMonoidHom)
        (splitLevel p₀ τ J Lp Kaway hsplit) := by
    intro u hu y' x hx
    refine HeckeFactorization.mem_firstFixed.mpr fun l hl => ?_
    change πf (localInclusion p₀ τ l) x = x
    apply hinj
    rw [equiv_localInclusion, hx, LinearMap.rTensor_tmul]
    congr 1
    exact (Representation.mem_invariants _ _).1 hu ⟨l, hl⟩
  let S : Submodule K V :=
    (LinearMap.range (TensorProduct.mk K Vp Va u₀)).comap e.toLinearEquiv.toLinearMap
  have hmemS : ∀ x : V, x ∈ S ↔ ∃ y' : Va, u₀ ⊗ₜ[K] y' = e x := fun x => Iff.rfl
  have hSW : S ≤ HeckeFactorization.firstFixed (πf.comp (localSplit p₀ τ).symm.toMonoidHom)
      (splitLevel p₀ τ J Lp Kaway hsplit) := by
    intro x hx
    obtain ⟨y', hy'⟩ := (hmemS x).mp hx
    exact hfixed hu₀fix y' x hy'.symm
  have hS0 : S ≠ ⊥ := by
    intro hbot
    have hmem : e.symm (u₀ ⊗ₜ[K] y) ∈ S := (hmemS _).mpr ⟨y, (e.apply_symm_apply _).symm⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h := congrArg (fun x => rightContract φ (e x)) hmem
    simp only [e.apply_symm_apply, rightContract_tmul, hy, one_smul, map_zero] at h
    exact hu₀ h
  have hS₂ : ∀ g : τ.PrimeToPoints p₀, ∀ x ∈ S,
      (πf.comp (localSplit p₀ τ).symm.toMonoidHom) (1, g) x ∈ S := by
    intro g x hx
    obtain ⟨y', hy'⟩ := (hmemS x).mp hx
    refine (hmemS _).mpr ⟨πa g y', ?_⟩
    rw [hρ₂, equiv_awayInclusion, ← hy', LinearMap.lTensor_tmul]
  have hle := HeckeFactorization.firstFixed_le_descent (k := k) hadmρ hirrρ hcomm S hSW hS0 hS₂
  have hx := hle (hfixed hw y (e.symm (w ⊗ₜ[K] y)) (e.apply_symm_apply _))
  obtain ⟨y', hy'⟩ := (hmemS _).mp hx
  rw [e.apply_symm_apply] at hy'
  refine ⟨φ y', ?_⟩
  have h := congrArg (rightContract φ) hy'
  rwa [rightContract_tmul, rightContract_tmul, hy, one_smul] at h

include e hsplit in
/-- **Spherical functions act by their trace.** Let `π_f ≅ π_{p₀} ⊗ π^{p₀}` be admissible,
irreducible over an algebraically closed field `k` of characteristic zero, with a nonzero vector
fixed by `J = L_p × K^{p₀}`, and let the Hecke algebra of `L_p` over `k` be commutative. Then
every spherical function `f` with rational values acts on `π_f^J` by the scalar
`tr(f | π_{p₀}^{L_p})`.

A nonzero `J`-fixed vector has a nonzero contraction `u₀ ∈ π_{p₀}^{L_p}`, which spans
`π_{p₀}^{L_p}` (`exists_smul_eq_of_mem_fixedVectors`); `f` acts on this line by a scalar, which
is its trace, and the contractions of `f v` are those of the scalar multiple. -/
theorem splitLocalHeckeAction_eq_smul (k : Type) [Field k] [Algebra K k] [CharZero k]
    [IsAlgClosed k] (hcomm : ∀ a b : LevelHeckeAlgebra k Lp, a * b = b * a)
    (hadm : IsAdmissible πf)
    (hirr : Representation.IsIrreducible ((Module.End.baseChangeHom K k V).toMonoidHom.comp πf))
    (hfix : fixedVectors πf J.subgroup ≠ ⊥) (f : LevelHeckeAlgebra ℚ Lp)
    (v : fixedVectors πf J.subgroup) :
    splitLocalHeckeAction πf hsplit f v = KottwitzLocal.sphericalHeckeTrace πp f • v := by
  have hinj : ∀ a b : V, e a = e b → a = b := fun a b h => e.injective h
  -- a nonzero contraction `u₀`
  obtain ⟨v₀, hv₀, hv₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hfix
  have ht0 : e v₀ ≠ 0 := fun h => hv₀0 (hinj _ _ (h.trans (map_zero e).symm))
  obtain ⟨φ, hφ⟩ : ∃ φ : Va →ₗ[K] K, rightContract φ (e v₀) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact ht0 (eq_zero_of_forall_rightContract hcon)
  have hu₀fix : rightContract φ (e v₀) ∈ fixedVectors πp Lp :=
    rightContract_mem_fixedVectors e hsplit φ hv₀
  obtain ⟨y, hy⟩ : ∃ y : Va, φ y = 1 := by
    by_contra hcon
    push Not at hcon
    have hφ0 : φ = 0 := by
      ext y₀
      by_contra hy₀
      apply hcon ((φ y₀)⁻¹ • y₀)
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy₀]
    exact hφ (by rw [hφ0]; simp [rightContract])
  have hline : ∀ w ∈ fixedVectors πp Lp, ∃ c : K, c • rightContract φ (e v₀) = w :=
    fun w hw => exists_smul_eq_of_mem_fixedVectors e hsplit k hcomm hadm hirr hu₀fix hφ φ hy hw
  -- `f` acts on the line by its trace
  let u : fixedVectors πp Lp := ⟨rightContract φ (e v₀), hu₀fix⟩
  have hspan : fixedVectors πp Lp = K ∙ rightContract φ (e v₀) := by
    apply le_antisymm
    · intro w hw
      obtain ⟨c, hc⟩ := hline w hw
      exact Submodule.mem_span_singleton.mpr ⟨c, hc⟩
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hu₀fix
  have hfin : Module.finrank K (fixedVectors πp Lp) = 1 := by
    rw [hspan]
    exact finrank_span_singleton hφ
  have : Module.Finite K (fixedVectors πp Lp) := Module.finite_of_finrank_eq_succ hfin
  obtain ⟨c₀, hc₀⟩ := hline _ (KottwitzLocal.sphericalHeckeAction πp f u).2
  have hF : KottwitzLocal.sphericalHeckeAction πp f = c₀ • LinearMap.id := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨c, hc⟩ := hline w w.2
    have hw : w = c • u := Subtype.ext hc.symm
    rw [hw, map_smul, LinearMap.smul_apply, LinearMap.id_apply, smul_comm]
    congr 1
    exact Subtype.ext hc₀.symm
  have htr : KottwitzLocal.sphericalHeckeTrace πp f = c₀ := by
    rw [KottwitzLocal.sphericalHeckeTrace, hF, map_smul, LinearMap.trace_id, hfin, Nat.cast_one,
      smul_eq_mul, mul_one]
  -- conclusion
  rw [htr]
  apply Subtype.ext
  apply hinj
  refine ext_rightContract fun ψ => ?_
  rw [rightContract_splitLocalHeckeAction, hF, LinearMap.smul_apply, LinearMap.id_apply,
    Submodule.coe_smul, Submodule.coe_mk, Submodule.coe_smul, map_smul, map_smul]

end Spherical

end Langlands.Shimura.KottwitzUnramified
