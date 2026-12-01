import Langlands.Representation.Finite.ModularArtinInduction
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Additive functions on representations of a cyclic group invariant under its automorphisms

Let `G` be a finite cyclic group and `Λ` a field. A real-valued function `f` on the
representations of `G` over `Λ` that is additive on short exact sequences of finite-dimensional
representations, invariant under restriction along automorphisms of `G`, and zero on the
permutation representations `Λ[G ⧸ K]` for all subgroups `K`, vanishes on every finite-dimensional
representation (`Langlands.FiniteRep.cyclicTwistInvariantVanishing`, stated as
`Langlands.FiniteRep.CyclicTwistInvariantVanishingStatement`). No condition on the
characteristic of `Λ` is needed.

Since `ℝ` is a `ℚ`-vector space, this says that the classes of the permutation representations
`Λ[G ⧸ K]` span `ℚ ⊗ R_Λ(G)_{Aut G}`, the `Aut(G)`-coinvariants of the Grothendieck group of
finite-dimensional representations. For `Λ = ℚ` the group `Aut(G)` acts trivially on `R_ℚ(G)`
(Serre, *Linear Representations of Finite Groups*, §13.1, Theorem 29 (b), p. 102), and the
statement is the case of a cyclic group of Serre's Theorem 30 (p. 103): `ℚ ⊗ R_ℚ(G)` is spanned by
the characters of the permutation representations on `G ⧸ C`, `C` cyclic. The general statement is
derived here. Its proof follows the pattern of Serre's proof of Theorem 30' (pp. 103–104), an
induction in which the terms attached to the generators of one cyclic group are all equal and the
others vanish by the induction hypothesis; characters of `G` take the place of elements, and
automorphisms of `G` that of the Galois group of `ℚ(μ_m)/ℚ`.

## Proof

* `Additive`: additive functions vanish on zero representations and add up on finite products
  (`sum_piRep`).
* `Lines`: over a field `L` over which `X ^ |G| - 1` splits, every nonzero finite-dimensional
  representation contains a line on which `G` acts by a character `χ : G →* Lˣ`
  (`exists_eigenline`); by induction on the dimension, an additive function vanishing on all
  character lines `lineRep χ` vanishes on all finite-dimensional representations
  (`eq_zero_of_forall_lineRep`).
* `Twist`: for `j` prime to `[G : ker χ]`, `χ ^ j` is `χ` composed with a power automorphism of `G`
  (`exists_mulEquiv_comp_eq_pow`).
* `Eigenbasis`: `L[G ⧸ ker χ]` is the direct sum of the lines of `χ ^ j`, `j < [G : ker χ]`
  (`piLineRepIsoFunRep`).
* `Split`: by strong induction on `[G : ker χ]`, the value on `lineRep χ` vanishes: in the sum over
  `j` the terms with `j` prime to the index all equal it, and the others vanish by induction
  (`eq_zero_of_splits`).
* `Descent`: for general `Λ`, with `L` the splitting field of `X ^ |G| - 1`, apply `Split` to
  `V ↦ f (restrictRep Λ V)`; restriction of scalars sends `L[G ⧸ K]` to `[L : Λ]` copies of
  `Λ[G ⧸ K]` (`restrictFunRepIso`) and `L ⊗_Λ M` to `[L : Λ]` copies of `M`
  (`restrictBaseChangeIso`).
-/

noncomputable section

universe u v

open CategoryTheory Limits Module Polynomial
open scoped TensorProduct
open Langlands.GaloisCohomology (funRep funRep_apply piFamilyRep piFamilyRep_apply)
open Langlands.FiniteRep.ModularArtin (IsAdditive shortExact_of_function zeroRep)

namespace Langlands.FiniteRep.CyclicTwist

section Additive

variable {k : Type v} [Field k] {G : Type u} [Group G] {f : Rep.{max u v} k G → ℝ}

/-- The underlying linear maps of a short exact sequence of representations form an exact
sequence. -/
theorem function_exact_of_shortExact {S : ShortComplex (Rep.{max u v} k G)} (hS : S.ShortExact) :
    Function.Exact S.f.hom S.g.hom := by
  have h := (ShortComplex.exact_map_iff_of_faithful S
    (forget₂ (Rep.{max u v} k G) (ModuleCat k))).2 hS.exact
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h

/-- An additive function vanishes on a zero representation. -/
theorem eq_zero_of_subsingleton (hf : IsAdditive f) (A : Rep.{max u v} k G)
    [Subsingleton A.V] : f A = 0 := by
  have : FiniteDimensional k A.V := Module.Finite.of_finite
  have h := hf _ (shortExact_of_function (0 : A ⟶ A) (0 : A ⟶ A) (by simp)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => ⟨0, Subsingleton.elim _ _⟩)
    (fun _ => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩))
    inferInstance
  simp only at h
  linarith

/-- The product `∏_{i < m} V_i` of finitely many representations, as an object of `Rep`. -/
abbrev piRep {m : ℕ} (V : Fin m → Rep.{max u v} k G) : Rep.{max u v} k G :=
  Rep.of (piFamilyRep (fun i => (V i).V) (fun i => (V i).ρ))

/-- The inclusion of the first factor `V₀ → ∏_{i ≤ m} V_i`. -/
def piRepIncl {m : ℕ} (V : Fin (m + 1) → Rep.{max u v} k G) : V 0 ⟶ piRep V :=
  Rep.ofHom ((LinearMap.single k (fun i => (V i).V) 0).intertwiningMap_of_isIntertwiningMap _ _
    fun g x => by
      funext i
      by_cases hi : i = 0
      · subst hi
        simp [piFamilyRep_apply]
      · simp [piFamilyRep_apply, hi])

/-- The projection `∏_{i ≤ m} V_i → ∏_{i < m} V_{i+1}` forgetting the first factor. -/
def piRepTail {m : ℕ} (V : Fin (m + 1) → Rep.{max u v} k G) :
    piRep V ⟶ piRep (fun i : Fin m => V i.succ) :=
  Rep.ofHom ((LinearMap.pi fun i : Fin m => LinearMap.proj (R := k) (φ := fun i => (V i).V)
    i.succ).intertwiningMap_of_isIntertwiningMap _ _ fun g x => by
      funext i
      simp [piFamilyRep_apply])

/-- An additive function is additive on finite products. -/
theorem sum_piRep (hf : IsAdditive f) :
    ∀ (m : ℕ) (V : Fin m → Rep.{max u v} k G) [∀ i, FiniteDimensional k (V i).V],
      f (piRep V) = ∑ i, f (V i)
  | 0, V, _ => by
    have : Subsingleton (piRep V).V := inferInstanceAs (Subsingleton (∀ i : Fin 0, (V i).V))
    rw [eq_zero_of_subsingleton hf, Finset.univ_eq_empty, Finset.sum_empty]
  | m + 1, V, _ => by
    have hS := shortExact_of_function (piRepIncl V) (piRepTail V)
      (by ext x i; simp [piRepIncl, piRepTail, Fin.succ_ne_zero])
      (fun x y h => by simpa [piRepIncl] using congrFun h 0)
      (fun y => ⟨Fin.cons 0 y, by funext i; simp [piRepTail]⟩)
      (fun y => by
        constructor
        · intro hy
          refine ⟨y 0, funext fun i => ?_⟩
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [piRepIncl]
          · have hj : y j.succ = 0 := congrFun hy j
            simp [piRepIncl, Fin.succ_ne_zero, hj]
        · rintro ⟨x, rfl⟩
          funext i
          simp [piRepIncl, piRepTail, Fin.succ_ne_zero]
          rfl)
    have h := hf _ hS (inferInstanceAs (FiniteDimensional k (∀ i, (V i).V)))
    simp only at h
    rw [h, sum_piRep hf m (fun i : Fin m => V i.succ), Fin.sum_univ_succ]

end Additive

section Lines

variable {L : Type v} [Field L] {G : Type u} [Group G]

/-- The representation of `G` on (a universe lift of) `L` in which `x` acts by multiplication
by `χ x`. -/
def lineRepresentation (χ : G →* Lˣ) : Representation L G (ULift.{u} L) where
  toFun x := (χ x : L) • LinearMap.id
  map_one' := by
    ext c
    simp
  map_mul' x y := by
    ext c
    simp only [map_mul, Units.val_mul, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
      Module.End.mul_apply, map_smul, smul_smul, mul_comm]

@[simp]
theorem lineRepresentation_apply (χ : G →* Lˣ) (x : G) (c : ULift.{u} L) :
    lineRepresentation χ x c = (χ x : L) • c :=
  rfl

/-- The one-dimensional representation of `G` given by a character `χ : G →* Lˣ`. -/
abbrev lineRep (χ : G →* Lˣ) : Rep.{max u v} L G :=
  Rep.of (lineRepresentation χ)

theorem lineRep_ρ_apply (χ : G →* Lˣ) (x : G) (c : ULift.{u} L) :
    (lineRep χ).ρ x c = (χ x : L) • c :=
  rfl

instance (χ : G →* Lˣ) : FiniteDimensional L (lineRep χ).V :=
  Module.Finite.equiv (ULift.moduleEquiv (R := L) (M := L)).symm

/-- Restricting a character line along an endomorphism of `G` gives the line of the composed
character. -/
theorem res_lineRep (χ : G →* Lˣ) (α : G →* G) :
    Rep.res α (lineRep χ) = lineRep (χ.comp α) :=
  rfl

/-- If a nonzero vector spans a line stable under `G`, then `G` acts on it through a
character. -/
theorem exists_character_of_smul {V : Rep.{max u v} L G} {v : V.V} (hv : v ≠ 0)
    (h : ∀ x, ∃ c : L, V.ρ x v = c • v) : ∃ χ : G →* Lˣ, ∀ x, V.ρ x v = (χ x : L) • v := by
  choose c hc using h
  have uniq : ∀ a b : L, a • v = b • v → a = b := fun a b hab => smul_left_injective L hv hab
  let χ₀ : G →* L :=
    { toFun := c
      map_one' := uniq _ _ (by rw [← hc, map_one, Module.End.one_apply, one_smul])
      map_mul' := fun x y => uniq _ _ (by
        rw [← hc, map_mul, Module.End.mul_apply, hc y, map_smul, hc x, smul_smul, mul_comm]) }
  exact ⟨χ₀.toHomUnits, fun x => hc x⟩

/-- The index of the kernel of a homomorphism out of a group generated by `g` is the order of
the image of `g`. -/
theorem index_ker_eq_orderOf {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g) {M : Type*} [Group M]
    (ψ : G →* M) : ψ.ker.index = orderOf (ψ g) := by
  rw [Subgroup.index_ker, ← Nat.card_zpowers, ← MonoidHom.map_zpowers,
    (Subgroup.eq_top_iff' _).2 hg, ← MonoidHom.range_eq_map]

variable [Finite G] [IsCyclic G]

/-- If `X ^ |G| - 1` splits over `L`, every nonzero finite-dimensional representation of the
finite cyclic group `G` contains a line on which `G` acts through a character. -/
theorem exists_eigenline (hsplit : Splits (X ^ Nat.card G - 1 : L[X])) (V : Rep.{max u v} L G)
    [FiniteDimensional L V.V] [Nontrivial V.V] :
    ∃ (χ : G →* Lˣ) (v : V.V), v ≠ 0 ∧ ∀ x, V.ρ x v = (χ x : L) • v := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  set T : Module.End L V.V := V.ρ g with hTdef
  have hT : aeval T (X ^ Nat.card G - 1 : L[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_one]
    rw [hTdef, ← map_pow, pow_card_eq_one', map_one, sub_self]
  have hne : (X ^ Nat.card G - 1 : L[X]) ≠ 0 := by
    simpa using X_pow_sub_C_ne_zero (R := L) Nat.card_pos 1
  have hsp : Splits (minpoly L T) := hsplit.of_dvd hne (minpoly.dvd L T hT)
  have hdeg : degree (minpoly L T) ≠ 0 :=
    (minpoly.degree_pos (Algebra.IsIntegral.isIntegral T)).ne'
  obtain ⟨ζ, hζ⟩ := hsp.exists_eval_eq_zero hdeg
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_of_isRoot hζ).exists_hasEigenvector
  obtain ⟨χ, hχ⟩ := exists_character_of_smul hv.2 (V := V) fun x => by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, g ^ k = x :=
      (Submonoid.mem_powers_iff _ _).1 ((isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.2 (hg x))
    exact ⟨ζ ^ k, by rw [map_pow]; exact hv.pow_apply k⟩
  exact ⟨χ, v, hv.2, hχ⟩

variable {f : Rep.{max u v} L G → ℝ}

/-- If `X ^ |G| - 1` splits over `L`, an additive function vanishing on all character lines
vanishes on all finite-dimensional representations. -/
theorem eq_zero_of_forall_lineRep (hsplit : Splits (X ^ Nat.card G - 1 : L[X]))
    (hf : IsAdditive f) (hline : ∀ χ : G →* Lˣ, f (lineRep χ) = 0) (V : Rep.{max u v} L G)
    [FiniteDimensional L V.V] : f V = 0 := by
  induction hn : finrank L V.V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
  rcases subsingleton_or_nontrivial V.V with hV | hV
  · exact eq_zero_of_subsingleton hf V
  obtain ⟨χ, v, hv, hχ⟩ := exists_eigenline hsplit V
  let W : Submodule L V.V := L ∙ v
  have hW : ∀ x, W ≤ W.comap (V.ρ x) := by
    intro x w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    exact Submodule.mem_span_singleton.2 ⟨a * χ x, by rw [map_smul, hχ, smul_smul]⟩
  let i : lineRep χ ⟶ V := ConcreteCategory.ofHom (C := Rep.{max u v} L G)
    ((LinearMap.smulRight (ULift.moduleEquiv (R := L) (M := L)).toLinearMap v).intertwiningMap_of_isIntertwiningMap
      _ _ fun x c => by
        simp [hχ, smul_smul, mul_comm])
  have hS := shortExact_of_function i (Rep.mkQ V W hW)
    (by
      ext c
      exact (Submodule.Quotient.mk_eq_zero W).2
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)))
    (fun a b hab => ULift.ext (smul_left_injective L hv hab))
    (fun y => Submodule.mkQ_surjective W y)
    (fun y => by
      constructor
      · intro hy
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero W).1 hy)
        exact ⟨ULift.up a, rfl⟩
      · rintro ⟨c, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero W).2
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)))
  have h := hf _ hS ‹_›
  simp only at h
  rw [h, hline χ, zero_add]
  have hlt : finrank L (V.V ⧸ W) < n := by
    have h1 := Submodule.finrank_quotient_add_finrank W
    rw [finrank_span_singleton hv] at h1
    omega
  exact ih _ hlt _ rfl

end Lines

section Twist

variable {L : Type v} [Field L] {G : Type u} [Group G] [Finite G] [IsCyclic G]

/-- For a character `χ` of a finite cyclic group and `j` prime to the index of its kernel, `χ ^ j`
is the composition of `χ` with an automorphism of the group (a power map). -/
theorem exists_mulEquiv_comp_eq_pow (χ : G →* Lˣ) {j : ℕ} (hj : j.Coprime χ.ker.index) :
    ∃ α : G ≃* G, χ.comp α.toMonoidHom = χ ^ j := by
  let _ : CommGroup G := IsCyclic.commGroup
  have hdvd : χ.ker.index ∣ Nat.card G := Subgroup.index_dvd_card _
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨U, hU⟩ := ZMod.unitsMap_surjective hdvd (ZMod.unitOfCoprime j hj)
  have ha : (Nat.card G).Coprime (U : ZMod (Nat.card G)).val :=
    (ZMod.val_coe_unit_coprime U).symm
  have hmod : (U : ZMod (Nat.card G)).val ≡ j [MOD χ.ker.index] := by
    have h := congrArg (fun u : (ZMod χ.ker.index)ˣ => (u : ZMod χ.ker.index)) hU
    simp only [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at h
    rw [← ZMod.natCast_val] at h
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 h
  refine ⟨MulEquiv.mk' (powCoprime ha) (fun x y => mul_pow x y _), MonoidHom.ext fun x => ?_⟩
  have hx : χ x ^ χ.ker.index = 1 := by
    rw [← map_pow]
    exact Subgroup.pow_index_mem χ.ker x
  change χ (x ^ (U : ZMod (Nat.card G)).val) = χ x ^ j
  rw [map_pow]
  exact pow_eq_pow_iff_modEq.2 (hmod.of_dvd (orderOf_dvd_of_pow_eq_one hx))

end Twist

section Eigenbasis

variable {L : Type v} [Field L] {G : Type u} [Group G] [Finite G]

/-- The function `qK ↦ χ(q)⁻ʲ` on `G ⧸ ker χ`. -/
def powFun (χ : G →* Lˣ) (j : ℕ) : G ⧸ χ.ker → L :=
  fun y => (((QuotientGroup.kerLift χ y)⁻¹ ^ j : Lˣ) : L)

omit [Finite G] in
theorem powFun_mk (χ : G →* Lˣ) (j : ℕ) (q : G) :
    powFun χ j (q : G ⧸ χ.ker) = (((χ q)⁻¹ ^ j : Lˣ) : L) :=
  rfl

omit [Finite G] in
theorem powFun_smul (χ : G →* Lˣ) (j : ℕ) (x : G) (y : G ⧸ χ.ker) :
    powFun χ j (x⁻¹ • y) = (χ x : L) ^ j * powFun χ j y := by
  induction y using QuotientGroup.induction_on with
  | H q =>
    change powFun χ j ((x⁻¹ * q : G) : G ⧸ χ.ker) = _
    rw [powFun_mk, powFun_mk, map_mul, map_inv, mul_inv, inv_inv, mul_pow, Units.val_mul,
      Units.val_pow_eq_pow_val]

variable [IsCyclic G]

omit [Finite G] in
/-- The functions `powFun χ j`, `j < [G : ker χ]`, are linearly independent: they are
eigenvectors of a generator of `G` with the distinct eigenvalues `χ(g) ^ j`. -/
theorem linearIndependent_powFun (χ : G →* Lˣ) :
    LinearIndependent L (fun j : Fin χ.ker.index => powFun χ j) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let T : Module.End L (G ⧸ χ.ker → L) := funRep (G ⧸ χ.ker) (Representation.trivial L G L) g
  refine Module.End.eigenvectors_linearIndependent' T
    (fun j : Fin χ.ker.index => (χ g : L) ^ (j : ℕ)) ?_ _ fun j => ⟨?_, ?_⟩
  · intro i j hij
    have h : (χ g) ^ (i : ℕ) = (χ g) ^ (j : ℕ) := Units.ext (by simpa using hij)
    have hi : (i : ℕ) ∈ Set.Iio (orderOf (χ g)) := by
      rw [Set.mem_Iio, ← index_ker_eq_orderOf hg]
      exact i.isLt
    have hj : (j : ℕ) ∈ Set.Iio (orderOf (χ g)) := by
      rw [Set.mem_Iio, ← index_ker_eq_orderOf hg]
      exact j.isLt
    exact Fin.ext (pow_injOn_Iio_orderOf hi hj h)
  · refine Module.End.mem_eigenspace_iff.2 (funext fun y => ?_)
    simp only [T, funRep_apply, Representation.trivial_apply, powFun_smul, Pi.smul_apply,
      smul_eq_mul]
  · intro h
    have := congrFun h ((1 : G) : G ⧸ χ.ker)
    rw [powFun_mk] at this
    simp at this

/-- The permutation representation on `G ⧸ ker χ` is the direct sum of the lines of the
characters `χ ^ j`, `j < [G : ker χ]`. -/
def piLineRepIsoFunRep (χ : G →* Lˣ) :
    piRep (fun j : Fin χ.ker.index => lineRep (χ ^ (j : ℕ))) ≅
      Rep.of (funRep (G ⧸ χ.ker) (Representation.trivial L G L)) := by
  let Φ : (∀ _ : Fin χ.ker.index, ULift.{u} L) →ₗ[L] (G ⧸ χ.ker → L) :=
    ∑ j : Fin χ.ker.index, LinearMap.smulRight
      ((ULift.moduleEquiv (R := L) (M := L)).toLinearMap ∘ₗ LinearMap.proj j) (powFun χ j)
  have hΦ : ∀ c, Φ c = ∑ j, (c j).down • powFun χ j := fun c => by simp [Φ]
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    funext j
    exact ULift.ext (Fintype.linearIndependent_iff.1 (linearIndependent_powFun χ)
      (fun j => (c j).down) (by rw [← hΦ]; exact hc) j)
  have hfin : finrank L (∀ _ : Fin χ.ker.index, ULift.{u} L) = finrank L (G ⧸ χ.ker → L) := by
    classical
    let _ := Fintype.ofFinite (G ⧸ χ.ker)
    have e : (∀ _ : Fin χ.ker.index, ULift.{u} L) ≃ₗ[L] (Fin χ.ker.index → L) :=
      LinearEquiv.piCongrRight fun _ => ULift.moduleEquiv (R := L) (M := L)
    rw [e.finrank_eq, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
      ← Nat.card_eq_fintype_card]
    rfl
  haveI : Module.Finite L (ULift.{u} L) := Module.Finite.equiv (ULift.moduleEquiv (R := L) (M := L)).symm
  haveI : Module.Finite L (∀ _ : Fin χ.ker.index, ULift.{u} L) := Module.Finite.pi
  haveI : Finite (G ⧸ χ.ker) := inferInstance
  haveI : Module.Finite L (G ⧸ χ.ker → L) := Module.Finite.pi
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj
  refine Rep.mkIso (Representation.Equiv.mk (LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩)
    fun x => LinearMap.ext fun c => ?_)
  change Φ _ = funRep (G ⧸ χ.ker) (Representation.trivial L G L) x (Φ c)
  rw [hΦ, hΦ]
  funext y
  simp only [piFamilyRep_apply, lineRepresentation_apply, ULift.smul_down, MonoidHom.pow_apply,
    Units.val_pow_eq_pow_val, funRep_apply, Representation.trivial_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, powFun_smul]
  exact Finset.sum_congr rfl fun j _ => by ring

variable {f : Rep.{max u v} L G → ℝ}

/-- An additive function takes on the permutation representation on `G ⧸ ker χ` the sum of its
values on the lines of the characters `χ ^ j`, `j < [G : ker χ]`. -/
theorem funRep_eq_sum_lineRep (hf : IsAdditive f) (χ : G →* Lˣ) :
    f (Rep.of (funRep (G ⧸ χ.ker) (Representation.trivial L G L))) =
      ∑ j : Fin χ.ker.index, f (lineRep (χ ^ (j : ℕ))) := by
  rw [← hf.congr (piLineRepIsoFunRep χ), sum_piRep hf]

end Eigenbasis

section Split

variable {L : Type v} [Field L] {G : Type u} [Group G] [Finite G] [IsCyclic G]
  {f : Rep.{max u v} L G → ℝ}

/-- **Additive functions invariant under automorphisms, over a field splitting `X ^ |G| - 1`.**
Let `G` be a finite cyclic group and `L` a field over which `X ^ |G| - 1` splits. A real-valued
function on representations of `G` over `L` that is additive on short exact sequences, invariant
under restriction along automorphisms of `G`, and zero on the permutation representations
`L[G ⧸ K]`, vanishes on every finite-dimensional representation. -/
theorem eq_zero_of_splits (hsplit : Splits (X ^ Nat.card G - 1 : L[X])) (hf : IsAdditive f)
    (htw : ∀ (α : G ≃* G) (M : Rep.{max u v} L G), FiniteDimensional L M.V →
      f (Rep.res α.toMonoidHom M) = f M)
    (hperm : ∀ K : Subgroup G, f (Rep.of (funRep (G ⧸ K) (Representation.trivial L G L))) = 0)
    (M : Rep.{max u v} L G) [FiniteDimensional L M.V] : f M = 0 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  refine eq_zero_of_forall_lineRep hsplit hf (fun χ => ?_) M
  induction hm : χ.ker.index using Nat.strong_induction_on generalizing χ with
  | _ m ih =>
  have hpos : 0 < χ.ker.index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
  have hsum := funRep_eq_sum_lineRep hf χ
  rw [hperm] at hsum
  have hterm : ∀ j : Fin χ.ker.index, f (lineRep (χ ^ (j : ℕ))) =
      if Nat.Coprime j χ.ker.index then f (lineRep χ) else 0 := by
    intro j
    split_ifs with hj
    · obtain ⟨α, hα⟩ := exists_mulEquiv_comp_eq_pow χ hj
      rw [← hα, ← res_lineRep]
      exact htw α _ inferInstance
    · refine ih _ (lt_of_lt_of_eq ?_ hm) _ rfl
      have hord := index_ker_eq_orderOf hg χ
      rw [index_ker_eq_orderOf hg (χ ^ (j : ℕ)), MonoidHom.pow_apply]
      rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj0
      · rw [hj0, pow_zero, orderOf_one]
        by_contra h1
        apply hj
        have h1' : χ.ker.index = 1 := by omega
        rw [hj0, h1']
        exact Nat.coprime_one_right 0
      · rw [orderOf_pow' _ hj0.ne', ← hord]
        refine Nat.div_lt_self hpos ?_
        have hgcd : Nat.gcd χ.ker.index j ≠ 1 := fun h => hj (Nat.Coprime.symm h)
        have : 0 < Nat.gcd χ.ker.index j := Nat.gcd_pos_of_pos_left _ hpos
        omega
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : 0 < (Finset.univ.filter fun j : Fin χ.ker.index => Nat.Coprime j χ.ker.index).card := by
    refine Finset.card_pos.2 ⟨⟨1 % χ.ker.index, Nat.mod_lt _ hpos⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold Nat.Coprime
    rw [← Nat.gcd_rec, Nat.gcd_one_right]
  exact (mul_eq_zero.1 hsum.symm).resolve_left (by exact_mod_cast hcard.ne')

end Split

section Descent

variable {Λ : Type v} [Field Λ] {L : Type v} [Field L] [Algebra Λ L] {G : Type u} [Group G]

/-- The underlying type of a representation over `L`, to be regarded as a module over a
subfield `R` through `algebraMap R L`. -/
@[nolint unusedArguments]
def RestrictCarrier (_R : Type*) (V : Rep.{max u v} L G) : Type (max u v) :=
  V.V

instance (V : Rep.{max u v} L G) : AddCommGroup (RestrictCarrier Λ V) :=
  inferInstanceAs (AddCommGroup V.V)

instance (V : Rep.{max u v} L G) : Module L (RestrictCarrier Λ V) :=
  inferInstanceAs (Module L V.V)

instance (V : Rep.{max u v} L G) : Module Λ (RestrictCarrier Λ V) :=
  Module.compHom V.V (algebraMap Λ L)

theorem RestrictCarrier.smul_def (V : Rep.{max u v} L G) (c : Λ) (v : RestrictCarrier Λ V) :
    c • v = algebraMap Λ L c • v :=
  rfl

instance (V : Rep.{max u v} L G) : IsScalarTower Λ L (RestrictCarrier Λ V) :=
  ⟨fun a b v => by rw [RestrictCarrier.smul_def, Algebra.smul_def, mul_smul]⟩

variable (Λ) in
/-- Restriction of scalars from `L` to `Λ` of a representation over `L`. -/
def restrictRepresentation (V : Rep.{max u v} L G) : Representation Λ G (RestrictCarrier Λ V) where
  toFun x :=
    { toFun := fun v => (V.ρ x v : RestrictCarrier Λ V)
      map_add' := (V.ρ x).map_add
      map_smul' := fun c v => (V.ρ x).map_smul (algebraMap Λ L c) v }
  map_one' := by
    ext v
    exact congrArg (fun T : Module.End L V.V => T v) (map_one V.ρ)
  map_mul' x y := by
    ext v
    exact congrArg (fun T : Module.End L V.V => T v) (map_mul V.ρ x y)

theorem restrictRepresentation_apply (V : Rep.{max u v} L G) (x : G) (v : RestrictCarrier Λ V) :
    restrictRepresentation Λ V x v = V.ρ x v :=
  rfl

variable (Λ) in
/-- Restriction of scalars from `L` to `Λ`, as a map of objects `Rep L G → Rep Λ G`. -/
abbrev restrictRep (V : Rep.{max u v} L G) : Rep.{max u v} Λ G :=
  Rep.of (restrictRepresentation Λ V)

instance [FiniteDimensional Λ L] (V : Rep.{max u v} L G) [FiniteDimensional L V.V] :
    FiniteDimensional Λ (restrictRep Λ V).V := by
  have : Module.Finite L (RestrictCarrier Λ V) := ‹FiniteDimensional L V.V›
  exact Module.Finite.trans L (RestrictCarrier Λ V)

variable (Λ) in
/-- Restriction of scalars of a morphism of representations. -/
def restrictMap {V W : Rep.{max u v} L G} (φ : V ⟶ W) : restrictRep Λ V ⟶ restrictRep Λ W :=
  Rep.ofHom ((
    { toFun := fun v => (φ.hom v : RestrictCarrier Λ W)
      map_add' := φ.hom.toLinearMap.map_add
      map_smul' := fun c v => φ.hom.toLinearMap.map_smul (algebraMap Λ L c) v } :
      RestrictCarrier Λ V →ₗ[Λ] RestrictCarrier Λ W).intertwiningMap_of_isIntertwiningMap
    _ _ fun x v => Rep.hom_comm_apply φ x v)

/-- Restriction of scalars commutes with restriction along a group endomorphism. -/
theorem restrictRep_res (α : G →* G) (V : Rep.{max u v} L G) :
    restrictRep Λ (Rep.res α V) = Rep.res α (restrictRep Λ V) :=
  rfl

/-- An additive function composed with restriction of scalars along a finite extension is
additive. -/
theorem isAdditive_restrict [FiniteDimensional Λ L] {f : Rep.{max u v} Λ G → ℝ}
    (hf : IsAdditive f) : IsAdditive (fun V : Rep.{max u v} L G => f (restrictRep Λ V)) := by
  intro S hS hfd
  have hi : Function.Injective S.f.hom := (Rep.mono_iff_injective S.f).1 hS.mono_f
  have hp : Function.Surjective S.g.hom := (Rep.epi_iff_surjective S.g).1 hS.epi_g
  have hex := function_exact_of_shortExact hS
  have hS' := shortExact_of_function (restrictMap Λ S.f) (restrictMap Λ S.g)
    (by
      ext v
      exact hex.apply_apply_eq_zero (x := (v : S.X₁.V)))
    hi hp hex
  exact hf _ hS' inferInstance

/-- A representation over `Λ` isomorphic, through a `Λ`-linear equivalence compatible with the
actions, to the restriction of scalars of a representation over `L`. -/
def isoRestrictRep (W : Rep.{max u v} Λ G) (V : Rep.{max u v} L G) [Module Λ V.V]
    [IsScalarTower Λ L V.V] (e : W.V ≃ₗ[Λ] V.V) (he : ∀ x w, e (W.ρ x w) = V.ρ x (e w)) :
    W ≅ restrictRep Λ V :=
  Rep.mkIso (Representation.Equiv.mk
    ({ toFun := fun w => (e w : RestrictCarrier Λ V)
       invFun := fun v => e.symm v
       map_add' := fun a b => map_add e a b
       map_smul' := fun c w => by
         change e (c • w) = (algebraMap Λ L c) • e w
         rw [map_smul, algebraMap_smul]
       left_inv := e.left_inv
       right_inv := e.right_inv } : W.V ≃ₗ[Λ] RestrictCarrier Λ V)
    fun x => LinearMap.ext fun w => he x w)

/-- The `Λ`-linear equivalence `(ι → Y → Λ) ≃ (Y → L)` given by a basis of `L` over `Λ`. -/
def piFunEquiv {ι : Type*} [Fintype ι] (b : Basis ι Λ L) (Y : Type*) :
    (ι → Y → Λ) ≃ₗ[Λ] (Y → L) where
  toFun c y := b.equivFun.symm fun i => c i y
  invFun F i y := b.equivFun (F y) i
  map_add' c c' := by
    funext y
    exact map_add b.equivFun.symm (fun i => c i y) (fun i => c' i y)
  map_smul' a c := by
    funext y
    exact map_smul b.equivFun.symm a (fun i => c i y)
  left_inv c := by
    funext i y
    exact congrFun (b.equivFun.apply_symm_apply fun i => c i y) i
  right_inv F := by
    funext y
    exact b.equivFun.symm_apply_apply (F y)

variable [FiniteDimensional Λ L]

variable (Λ L) in
/-- Restricting the permutation representation `L[G ⧸ K]` to `Λ` gives `[L : Λ]` copies of
`Λ[G ⧸ K]`. -/
def restrictFunRepIso (K : Subgroup G) :
    piRep (fun _ : Fin (finrank Λ L) => Rep.of (funRep (G ⧸ K) (Representation.trivial Λ G Λ))) ≅
      restrictRep Λ (Rep.of (funRep (G ⧸ K) (Representation.trivial L G L))) :=
  isoRestrictRep _ (Rep.of (funRep (G ⧸ K) (Representation.trivial L G L)))
    (piFunEquiv (Module.finBasis Λ L) (G ⧸ K)) fun x c => by
      funext y
      rfl

variable (L) in
/-- Extension of scalars from `Λ` to `L` of a representation over `Λ`. -/
def baseChangeRepresentation (M : Rep.{max u v} Λ G) : Representation L G (L ⊗[Λ] M.V) where
  toFun x := (M.ρ x).baseChange L
  map_one' := by
    rw [map_one]
    exact LinearMap.baseChange_one Λ M.V
  map_mul' x y := by
    rw [map_mul]
    exact LinearMap.baseChange_mul _ _

omit [FiniteDimensional Λ L] in
theorem baseChangeRepresentation_apply (M : Rep.{max u v} Λ G) (x : G) (t : L ⊗[Λ] M.V) :
    baseChangeRepresentation L M x t = (M.ρ x).baseChange L t :=
  rfl

variable (L) in
/-- Extension of scalars from `Λ` to `L`, as a map of objects `Rep Λ G → Rep L G`. -/
abbrev baseChangeRep (M : Rep.{max u v} Λ G) : Rep.{max u v} L G :=
  Rep.of (baseChangeRepresentation L M)

variable (L) in
/-- Restricting the extension of scalars `L ⊗ M` back to `Λ` gives `[L : Λ]` copies of `M`. -/
def restrictBaseChangeIso (M : Rep.{max u v} Λ G) :
    piRep (fun _ : Fin (finrank Λ L) => M) ≅ restrictRep Λ (baseChangeRep L M) := by
  let b := Module.finBasis Λ L
  let e : (Fin (finrank Λ L) → M.V) ≃ₗ[Λ] L ⊗[Λ] M.V :=
    (Finsupp.linearEquivFunOnFinite Λ M.V (Fin (finrank Λ L))).symm ≪≫ₗ
      (TensorProduct.equivFinsuppOfBasisLeft b).symm
  have he : ∀ c, e c = ∑ i, b i ⊗ₜ[Λ] c i := fun c => by
    simp only [e, LinearEquiv.trans_apply, TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
    rw [Finsupp.sum_fintype _ _ fun i => TensorProduct.tmul_zero _ _]
    rfl
  refine isoRestrictRep _ (baseChangeRep L M) e fun x c => ?_
  change e (fun i => M.ρ x (c i)) = baseChangeRepresentation L M x (e c)
  rw [he, he, baseChangeRepresentation_apply, map_sum]
  simp only [LinearMap.baseChange_tmul]

end Descent

section Main

variable {Λ : Type v} [Field Λ] {G : Type u} [Group G] [Finite G] [IsCyclic G]
  {f : Rep.{max u v} Λ G → ℝ}

/-- **Additive functions on representations of a finite cyclic group invariant under its
automorphisms.** Let `G` be a finite cyclic group and `Λ` a field. A real-valued function on
representations of `G` over `Λ` that is additive on short exact sequences (with finite-dimensional
middle term), invariant under restriction along automorphisms of `G` (on finite-dimensional
representations), and zero on the permutation representations `Λ[G ⧸ K]` for all subgroups `K`,
vanishes on every finite-dimensional representation. -/
theorem eq_zero_of_twist_invariant (hf : IsAdditive f)
    (htw : ∀ (α : G ≃* G) (M : Rep.{max u v} Λ G), FiniteDimensional Λ M.V →
      f (Rep.res α.toMonoidHom M) = f M)
    (hperm : ∀ K : Subgroup G, f (Rep.of (funRep (G ⧸ K) (Representation.trivial Λ G Λ))) = 0)
    (M : Rep.{max u v} Λ G) [FiniteDimensional Λ M.V] : f M = 0 := by
  let L := SplittingField (X ^ Nat.card G - 1 : Λ[X])
  have hsplit : Splits (X ^ Nat.card G - 1 : L[X]) := by
    have h := SplittingField.splits (X ^ Nat.card G - 1 : Λ[X])
    simpa only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one] using h
  have h := eq_zero_of_splits (L := L) (f := fun V => f (restrictRep Λ V)) hsplit
    (isAdditive_restrict hf)
    (fun α V hV => by
      have := hV
      exact htw α (restrictRep Λ V) inferInstance)
    (fun K => by
      rw [← hf.congr (restrictFunRepIso Λ L K), sum_piRep hf]
      simp [hperm])
    (baseChangeRep L M)
  change f (restrictRep Λ (baseChangeRep L M)) = 0 at h
  rw [← hf.congr (restrictBaseChangeIso L M), sum_piRep hf, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 Module.finrank_pos.ne')

end Main

end Langlands.FiniteRep.CyclicTwist

namespace Langlands.FiniteRep

/-- **Additive functions on representations of a finite cyclic group invariant under its
automorphisms.** Let `Λ` be a field and `G` a finite cyclic group. Let `f` be a real-valued
function on the representations of `G` over `Λ` such that

* `f` is additive on short exact sequences `0 → X₁ → X₂ → X₃ → 0` with `X₂` finite-dimensional,
* `f (Rep.res α M) = f M` for every automorphism `α` of `G` and every finite-dimensional
  representation `M`, and
* `f` vanishes on the permutation representation `Λ[G ⧸ K]` (functions `G ⧸ K → Λ`) for every
  subgroup `K` of `G`.

Then `f M = 0` for every finite-dimensional representation `M` of `G` over `Λ`. -/
def CyclicTwistInvariantVanishingStatement : Prop :=
  ∀ (Λ : Type v) [Field Λ] (G : Type u) [Group G] [Finite G] [IsCyclic G]
    (f : Rep.{max u v} Λ G → ℝ),
    (∀ S : ShortComplex (Rep.{max u v} Λ G), S.ShortExact → FiniteDimensional Λ S.X₂.V →
      f S.X₂ = f S.X₁ + f S.X₃) →
    (∀ (α : G ≃* G) (M : Rep.{max u v} Λ G), FiniteDimensional Λ M.V →
      f (Rep.res α.toMonoidHom M) = f M) →
    (∀ K : Subgroup G, f (Rep.of (funRep (G ⧸ K) (Representation.trivial Λ G Λ))) = 0) →
    ∀ M : Rep.{max u v} Λ G, FiniteDimensional Λ M.V → f M = 0

/-- Proof of `CyclicTwistInvariantVanishingStatement`, by
`Langlands.FiniteRep.CyclicTwist.eq_zero_of_twist_invariant`. -/
theorem cyclicTwistInvariantVanishing : CyclicTwistInvariantVanishingStatement.{u, v} :=
  fun _ _ _ _ _ _ _ hf htw hperm M _ => CyclicTwist.eq_zero_of_twist_invariant hf htw hperm M

end Langlands.FiniteRep
