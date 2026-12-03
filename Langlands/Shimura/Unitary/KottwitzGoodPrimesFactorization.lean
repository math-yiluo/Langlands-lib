import Langlands.Shimura.Unitary.KottwitzGoodPrimesStatement
import Langlands.Shimura.Unitary.UnramifiedChartHeckeStatement
import Langlands.Shimura.Unitary.HarrisCMTypePlaces
import Langlands.Shimura.Unitary.PointsSplit
import Langlands.Representation.Smooth.Factorization.HeckeCommutativeFactorization
import Langlands.Representation.CuspidalSupport.GroupTransport

/-! # Factorization of a finite adelic representation at Kottwitz good primes

For the unitary similitude group `G` of Kottwitz's data `σ`, a compact open level `U` of
`G(𝔸_f)` and an admissible representation `π_f` of `G(𝔸_f)` over a field `K` of
characteristic zero which is irreducible over `K̄`, the theorem
`exists_goodPrimes_factorization` derives from the cofiniteness of Kottwitz good primes
(`KottwitzGoodPrimesCofiniteStatement`) and the commutativity of the Hecke algebras of
standard unramified chart levels (`UnramifiedChartHeckeCommutativeStatement`) that at almost
every prime `p₀` the level `U` is a chart level times a prime-to-`p₀` subgroup and
`π_f ≅ π_{p₀} ⊗ π^{p₀}` over `K`. See `KottwitzGoodPrimesFactorization.md`.
-/

noncomputable section

open NumberField IsDedekindDomain
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzUnramified

open Langlands.Global

section Place

variable (p₀ : ℕ) [Fact p₀.Prime]

/-- The place of `ℚ` at `p₀` is the only finite place whose prime ideal contains `p₀`. -/
abbrev uniqueDividingPlace : Unique {v : Langlands.Global.FinitePlace ℚ // (p₀ : 𝓞 ℚ) ∈ v.asIdeal} where
  default := ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩
  uniq v := Subtype.ext (eq_rationalPrimePlace p₀ v.2)

/-- Evaluation at the place of `p₀` identifies the product `Π_{v ∣ p₀} ℚ_v` with `ℚ_{p₀}`. -/
def dividingCompletionEquiv :
    (Π v : {v : Langlands.Global.FinitePlace ℚ // (p₀ : 𝓞 ℚ) ∈ v.asIdeal}, FiniteCompletion ℚ v.1) ≃A[ℚ]
      FiniteCompletion ℚ (rationalPrimePlace p₀) :=
  letI := uniqueDividingPlace p₀
  { toEquiv := (Homeomorph.piUnique fun v : {v : Langlands.Global.FinitePlace ℚ // (p₀ : 𝓞 ℚ) ∈ v.asIdeal} =>
        FiniteCompletion ℚ v.1).toEquiv
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl
    continuous_toFun := (Homeomorph.piUnique fun v : {v : Langlands.Global.FinitePlace ℚ // (p₀ : 𝓞 ℚ) ∈ v.asIdeal} =>
        FiniteCompletion ℚ v.1).continuous_toFun
    continuous_invFun := (Homeomorph.piUnique fun v : {v : Langlands.Global.FinitePlace ℚ // (p₀ : 𝓞 ℚ) ∈ v.asIdeal} =>
        FiniteCompletion ℚ v.1).continuous_invFun }

variable {A : Type} [Ring A] [Algebra ℚ A] (τ : AlgebraInvolution ℚ A) [Module.Finite ℚ A]

/-- The local evaluation `G(Π_{v ∣ p₀} ℚ_v) → G(ℚ_{p₀})` as an isomorphism of topological
groups. -/
def dividingLocalEquiv :
    τ.DividingPoints p₀ ≃ₜ* τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)) :=
  τ.pointsContinuousEquiv (dividingCompletionEquiv p₀)

theorem dividingLocalEquiv_apply (x : τ.DividingPoints p₀) :
    dividingLocalEquiv p₀ τ x =
      τ.dividingLocalMap p₀ ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩ x := by
  rw [dividingLocalEquiv, AlgebraInvolution.pointsContinuousEquiv_apply]
  exact congrArg (fun f => τ.pointsMap f x) (AlgHom.ext fun _ => rfl)

/-- The splitting `G(𝔸_f) ≃ G(ℚ_{p₀}) × G(𝔸_f^{p₀})`. -/
def localSplit :
    τ.FiniteAdelicPoints ≃ₜ*
      τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)) × τ.PrimeToPoints p₀ :=
  (τ.finiteAdelicPointsSplit p₀ (Fact.out : p₀.Prime).ne_zero).trans
    (ContinuousMulEquiv.mk'
      ((dividingLocalEquiv p₀ τ).toHomeomorph.prodCongr (Homeomorph.refl _))
      fun x y => Prod.ext (map_mul (dividingLocalEquiv p₀ τ) x.1 y.1) rfl)

theorem localSplit_apply (g : τ.FiniteAdelicPoints) :
    localSplit p₀ τ g =
      (dividingLocalEquiv p₀ τ (τ.finiteAdelicPointsSplit p₀ (Fact.out : p₀.Prime).ne_zero g).1,
        (τ.finiteAdelicPointsSplit p₀ (Fact.out : p₀.Prime).ne_zero g).2) :=
  rfl

theorem localSplit_apply_fst (g : τ.FiniteAdelicPoints) :
    (localSplit p₀ τ g).1 = τ.finiteLocalMap (rationalPrimePlace p₀) g := by
  rw [localSplit_apply]
  change dividingLocalEquiv p₀ τ
    (τ.finiteAdelicPointsSplit p₀ (Fact.out : p₀.Prime).ne_zero g).1 = _
  rw [dividingLocalEquiv_apply]
  exact τ.dividingLocalMap_finiteAdelicPointsSplit p₀ (Fact.out : p₀.Prime).ne_zero
    ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩ g

end Place

section Split

variable (p₀ : ℕ) [Fact p₀.Prime]
variable {A : Type} [Ring A] [Algebra ℚ A] (τ : AlgebraInvolution ℚ A) [Module.Finite ℚ A]
variable (J : CompactOpenLevel τ.FiniteAdelicPoints)
variable (Lp : Subgroup (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀))))
variable (Kaway : Subgroup (τ.PrimeToPoints p₀))

/-- If a subgroup `J` of `G(𝔸_f)` is the product of the pullback of `L_p ⊆ G(ℚ_{p₀})` and a
subgroup away from `p₀`, every element of `L_p` is the `p₀`-component of an element of `J`
with trivial component away from `p₀`. -/
theorem exists_mem_localSplit_eq {J : Subgroup τ.FiniteAdelicPoints}
    {Lp : Subgroup (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)))}
    {Kaway : Subgroup (τ.PrimeToPoints p₀)}
    (hsplit : J.map (τ.finiteAdelicPointsSplit p₀
        (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (τ.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
    {x : τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀))} (hx : x ∈ Lp) :
    ∃ j ∈ J, localSplit p₀ τ j = (x, 1) := by
  have hmem : (((dividingLocalEquiv p₀ τ).symm x, 1) :
      τ.DividingPoints p₀ × τ.PrimeToPoints p₀) ∈
      J.map (τ.finiteAdelicPointsSplit p₀
        (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom := by
    rw [hsplit]
    refine ⟨?_, one_mem _⟩
    change τ.dividingLocalMap p₀
      ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩
      ((dividingLocalEquiv p₀ τ).symm x) ∈ Lp
    rw [← dividingLocalEquiv_apply, ContinuousMulEquiv.apply_symm_apply]
    exact hx
  obtain ⟨j, hj, hje⟩ := Subgroup.mem_map.mp hmem
  refine ⟨j, hj, ?_⟩
  have hje' : τ.finiteAdelicPointsSplit p₀ (Fact.out : p₀.Prime).ne_zero j =
      ((dividingLocalEquiv p₀ τ).symm x, 1) := hje
  rw [localSplit_apply, hje', ContinuousMulEquiv.apply_symm_apply]

/-- Under the same product decomposition, `L_p` is the image of `J` under the `p₀`-component
of the splitting. -/
theorem coe_eq_image_localSplit_fst {J : Subgroup τ.FiniteAdelicPoints}
    {Lp : Subgroup (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)))}
    {Kaway : Subgroup (τ.PrimeToPoints p₀)}
    (hsplit : J.map (τ.finiteAdelicPointsSplit p₀
        (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (τ.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway) :
    (Lp : Set (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)))) =
      (fun g => (localSplit p₀ τ g).1) '' (J : Set τ.FiniteAdelicPoints) := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj, hje⟩ := exists_mem_localSplit_eq p₀ τ hsplit hx
    exact ⟨j, hj, by simp only [hje]⟩
  · rintro ⟨j, hj, rfl⟩
    have hmem : τ.finiteAdelicPointsSplit p₀ (Fact.out : p₀.Prime).ne_zero j ∈
        J.map (τ.finiteAdelicPointsSplit p₀
          (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom := ⟨j, hj, rfl⟩
    rw [hsplit] at hmem
    have h1 := hmem.1
    change τ.dividingLocalMap p₀
      ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩
      (τ.finiteAdelicPointsSplit p₀ (Fact.out : p₀.Prime).ne_zero j).1 ∈ Lp at h1
    rw [← dividingLocalEquiv_apply] at h1
    exact h1

/-- The `p₀`-component `L_p` of a compact open subgroup `J = L_p × K^{p₀}` of `G(𝔸_f)`, as a
compact open subgroup of `G(ℚ_{p₀})`. -/
def splitLevel
    (hsplit : J.subgroup.map (τ.finiteAdelicPointsSplit p₀
        (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (τ.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway) :
    CompactOpenLevel (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀))) where
  openSubgroup := ⟨Lp, by
    change IsOpen (Lp : Set (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀))))
    rw [coe_eq_image_localSplit_fst p₀ τ hsplit]
    exact (isOpenMap_fst.comp (localSplit p₀ τ).toHomeomorph.isOpenMap) _
      J.openSubgroup.isOpen⟩
  isCompact := by
    change IsCompact (Lp : Set (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀))))
    rw [coe_eq_image_localSplit_fst p₀ τ hsplit]
    exact J.isCompact.image (continuous_fst.comp (localSplit p₀ τ).continuous)

theorem splitLevel_subgroup
    (hsplit : J.subgroup.map (τ.finiteAdelicPointsSplit p₀
        (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (τ.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway) :
    (splitLevel p₀ τ J Lp Kaway hsplit).subgroup = Lp :=
  rfl

/-- **Factorization at a prime where a level splits.** Let `J = L_p × K^{p₀}` be a compact
open subgroup of `G(𝔸_f)` fixing a nonzero vector of an admissible representation `π_f` over
`K` whose extension of scalars to an algebraically closed field `k` of characteristic zero is
irreducible. If the Hecke algebra of `L_p` over `k` is commutative, then
`π_f ≅ π_{p₀} ⊗ π^{p₀}` over `K`. -/
theorem exists_equiv_tprod_of_split
    (hsplit : J.subgroup.map (τ.finiteAdelicPointsSplit p₀
        (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (τ.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
    {K : Type} [Field K] (k : Type) [Field k] [Algebra K k] [CharZero k] [IsAlgClosed k]
    (hcomm : ∀ a b : LevelHecke.LevelHeckeAlgebra k Lp, a * b = b * a)
    {V : Type} [AddCommGroup V] [Module K V] (πf : Representation K τ.FiniteAdelicPoints V)
    (hadm : IsAdmissible πf)
    (hirr : Representation.IsIrreducible
      ((Module.End.baseChangeHom K k V).toMonoidHom.comp πf))
    {v : V} (hv0 : v ≠ 0) (hJ : ∀ g ∈ J.subgroup, πf g v = v) :
    ∃ πp : SmoothRep.{0, 0, 0} K (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀))),
      ∃ πaway : Rep.{0} K (τ.PrimeToPoints p₀),
        Nonempty (πf.Equiv (Representation.tprod
          (πp.representation.comp (τ.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
          (πaway.ρ.comp ((MonoidHom.snd _ _).comp
            (τ.finiteAdelicPointsSplit p₀
              (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom)))) := by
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
  have hW : fixedVectors ((πf.comp (localSplit p₀ τ).symm.toMonoidHom).comp
      (MonoidHom.inl _ _)) (splitLevel p₀ τ J Lp Kaway hsplit).subgroup ≠ ⊥ := by
    intro hbot
    apply hv0
    have hvmem : v ∈ fixedVectors ((πf.comp (localSplit p₀ τ).symm.toMonoidHom).comp
        (MonoidHom.inl _ _)) (splitLevel p₀ τ J Lp Kaway hsplit).subgroup := by
      rintro ⟨l, hl⟩
      obtain ⟨j, hj, hje⟩ := exists_mem_localSplit_eq p₀ τ hsplit hl
      change πf ((localSplit p₀ τ).symm (l, 1)) v = v
      rw [← hje, hΦ]
      exact hJ j hj
    rw [hbot] at hvmem
    exact (Submodule.mem_bot K).mp hvmem
  obtain ⟨π₁, π₂, ⟨e⟩⟩ := HeckeFactorization.exists_equiv_tprod_of_forall
    (πf.comp (localSplit p₀ τ).symm.toMonoidHom) hadmρ hirrρ
    (splitLevel p₀ τ J Lp Kaway hsplit) hW hcomm
  refine ⟨π₁, π₂, ⟨Representation.Equiv.mk e.toLinearEquiv fun g => ?_⟩⟩
  have h := e.isIntertwining' (localSplit p₀ τ g)
  have hρg : (πf.comp (localSplit p₀ τ).symm.toMonoidHom) (localSplit p₀ τ g) = πf g := by
    change πf ((localSplit p₀ τ).symm (localSplit p₀ τ g)) = πf g
    rw [hΦ]
  rw [hρg] at h
  rw [Representation.tprod_apply] at h ⊢
  simp only [MonoidHom.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd] at h ⊢
  rw [localSplit_apply_fst] at h
  exact h

end Split

section Factorization

variable {E F A : Type}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable [Ring A] [Algebra F A] [Algebra E A] [IsScalarTower E F A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
variable {n : ℕ} (σ : CentralSimpleUnitaryData E F A n) [Module.Finite ℚ A]

/-- A vector of a smooth representation is fixed by a compact open level, as soon as the group
has one. -/
theorem exists_level_fixing {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
    {π : Representation K G V} (hπ : IsSmooth π) (U : CompactOpenLevel G) (v : V) :
    ∃ J : CompactOpenLevel G, ∀ g ∈ J.subgroup, π g v = v := by
  obtain ⟨O, hO⟩ := hπ v
  refine ⟨⟨U.openSubgroup ⊓ O, U.isCompact.inter_right O.isClosed⟩, fun g hg => ?_⟩
  exact hO ⟨g, (Subgroup.mem_inf.mp hg).2⟩

/-- An irreducible extension of scalars comes from a nonzero space. -/
theorem exists_ne_zero_of_isIrreducible_baseChange {G : Type} [Monoid G] {K : Type} [Field K]
    (k : Type) [Field k] [Algebra K k] {V : Type} [AddCommGroup V] [Module K V]
    (π : Representation K G V)
    (hirr : Representation.IsIrreducible
      ((Module.End.baseChangeHom K k V).toMonoidHom.comp π)) :
    ∃ v : V, v ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨t, ht⟩ := Langlands.CommutingFamily.exists_ne_zero_of_irreducible
    ((Module.End.baseChangeHom K k V).toMonoidHom.comp π)
  have h0 : ∀ t : k ⊗[K] V, t = 0 := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a x => rw [h x, TensorProduct.tmul_zero]
    | add s t hs ht => rw [hs, ht, add_zero]
  exact ht (h0 t)

omit [IsScalarTower E F A] [Module.Finite ℚ A] in
/-- The commutativity statement for chart levels, at the place of a rational prime. -/
theorem chartLevel_hecke_comm
    (hG2 : UnramifiedChartHeckeCommutativeStatement.{0, 0, 0, 0} σ.toSecondKindInvolution n)
    (p₀ : ℕ) [Fact p₀.Prime] (hunr : IsUnramifiedAt (rationalPrimePlace p₀) F)
    (c : UnramifiedChart σ.toSecondKindInvolution (rationalPrimePlace p₀) n)
    (k : Type) [Field k] (a b : LevelHecke.LevelHeckeAlgebra k c.level) : a * b = b * a :=
  hG2 (rationalPrimePlace p₀) hunr c k a b

omit [IsScalarTower E F A] in
/-- **Factorization at good primes.** Under the cofiniteness of Kottwitz good primes and the
commutativity of chart Hecke algebras, for every compact open level `U` and every admissible
representation `π_f` of `G(𝔸_f)` over a field `K` of characteristic zero whose extension of
scalars to an algebraically closed field `k` is irreducible, at almost every prime `p₀` the CM
field is unramified, `U` is a chart level times a prime-to-`p₀` subgroup, and
`π_f ≅ π_{p₀} ⊗ π^{p₀}` over `K`. -/
theorem exists_goodPrimes_factorization
    (hG1 : KottwitzGoodPrimesCofiniteStatement σ)
    (hG2 : UnramifiedChartHeckeCommutativeStatement.{0, 0, 0, 0} σ.toSecondKindInvolution n)
    (U : CompactOpenLevel σ.rationalInvolution.FiniteAdelicPoints)
    {K : Type} [Field K] [CharZero K] (k : Type) [Field k] [Algebra K k] [IsAlgClosed k]
    {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K σ.rationalInvolution.FiniteAdelicPoints V)
    (hadm : IsAdmissible πf)
    (hirr : Representation.IsIrreducible
      ((Module.End.baseChangeHom K k V).toMonoidHom.comp πf)) :
    ∃ S₂ : Finset ℕ, ∀ (p₀ : ℕ) [Fact p₀.Prime], p₀ ∉ S₂ →
      IsUnramifiedAt (rationalPrimePlace p₀) F ∧
      ∃ ch : UnramifiedChart σ.toSecondKindInvolution (rationalPrimePlace p₀) n,
        (∃ Kaway : Subgroup (σ.rationalInvolution.PrimeToPoints p₀),
          U.subgroup.map
              (σ.rationalInvolution.finiteAdelicPointsSplit p₀
                (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
            (ch.level.comap (σ.rationalInvolution.dividingLocalMap p₀
              ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod
              Kaway) ∧
        ∃ πp : SmoothRep.{0, 0, 0} K
            (LocalPoints σ.toSecondKindInvolution (rationalPrimePlace p₀)),
          ∃ πaway : Rep.{0} K (σ.rationalInvolution.PrimeToPoints p₀),
            Nonempty (πf.Equiv (Representation.tprod
              (πp.representation.comp
                (σ.rationalInvolution.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
              (πaway.ρ.comp ((MonoidHom.snd _ _).comp
                (σ.rationalInvolution.finiteAdelicPointsSplit p₀
                  (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom)))) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  obtain ⟨v, hv0⟩ := exists_ne_zero_of_isIrreducible_baseChange k πf hirr
  obtain ⟨J, hJ⟩ := exists_level_fixing hadm.1 U v
  obtain ⟨SU, hSU⟩ := hG1 U
  obtain ⟨SJ, hSJ⟩ := hG1 J
  refine ⟨SU ∪ SJ, fun p₀ _ hp => ?_⟩
  have hp₀ : p₀.Prime := Fact.out
  rw [Finset.mem_union, not_or] at hp
  -- the chart and the splitting of `U`
  obtain ⟨w, ⟨hunr, -⟩, Kℓ, Kaway, ⟨-, c, rfl⟩, hsplit⟩ := hSU p₀ hp₀ hp.1
  obtain rfl : w = ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩ :=
    Subtype.ext (eq_rationalPrimePlace p₀ w.2)
  refine ⟨hunr, c, ⟨Kaway, hsplit⟩, ?_⟩
  -- the chart and the splitting of `J`
  obtain ⟨w', ⟨hunr', -⟩, Kℓ', Kaway', ⟨-, c', rfl⟩, hsplit'⟩ := hSJ p₀ hp₀ hp.2
  obtain rfl : w' = ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩ :=
    Subtype.ext (eq_rationalPrimePlace p₀ w'.2)
  exact exists_equiv_tprod_of_split p₀ σ.rationalInvolution J c'.level Kaway' hsplit' k
    (chartLevel_hecke_comm σ hG2 p₀ hunr' c' k) πf hadm hirr hv0 hJ

end Factorization

end Langlands.Shimura.KottwitzUnramified
