import Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryInfinitesimalParameter
import Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryZeroDiscreteSeries
import Langlands.Representation.RealReductive.DiscreteSeriesLowestKTypeStatement
import Langlands.Representation.RealReductive.DiscreteSeriesParametrizationStatement
import Langlands.Representation.RealReductive.Bridge.HarrisDistinguishedDiscreteSeriesLowestKTypeStatement

/-! # The distinguished lowest compact type from the general discrete-series statements -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal MeasureTheory Module

/-! ## General lemmas -/

/-- Membership in the space of vectors of `𝔱`-weight `ν` killed by the root spaces of the forms
in `Δₖ`. -/
theorem _root_.Langlands.RealReductive.RealReductiveGroup.mem_weight_inf_rootKernel_iff
    {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (Δₖ : Set (𝔱 →ₗ[ℝ] ℂ))
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (ν : 𝔱 →ₗ[ℝ] ℂ) (x : V) :
    x ∈ (⨅ X : 𝔱, LinearMap.ker
        (dπ ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) - ν X • LinearMap.id)) ⊓
      ⨅ α ∈ Δₖ, ⨅ Y : R.rootSpace 𝔱 α, LinearMap.ker (dπ (Y : R.complexLieAlgebra)) ↔
    (∀ X : 𝔱, dπ ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) x = ν X • x) ∧
      ∀ α ∈ Δₖ, ∀ Y ∈ R.rootSpace 𝔱 α, dπ Y x = 0 := by
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero, Subtype.forall]

/-- A linear equivalence carrying `S` onto `D` preserves the dimension. -/
theorem finrank_eq_of_forall_mem_iff {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (e : M ≃ₗ[ℂ] N) {S : Submodule ℂ M} {D : Submodule ℂ N}
    (h : ∀ y, y ∈ S ↔ e y ∈ D) : finrank ℂ S = finrank ℂ D := by
  have hSD : S.map (e : M →ₗ[ℂ] N) = D := by
    ext z
    rw [Submodule.mem_map_equiv, h, LinearEquiv.apply_symm_apply]
  rw [← hSD, LinearEquiv.finrank_map_eq]

/-- A vector `w` with injective real parts admits an injective integer grading ordered like
`Re w`: the number of entries of smaller real part. -/
theorem exists_grading_of_injective_re {n : ℕ} {w : Fin n → ℂ}
    (hw : Function.Injective fun j => (w j).re) :
    ∃ c : Fin n → ℤ, Function.Injective c ∧ ∀ a b, c b < c a ↔ (w b).re < (w a).re := by
  let c : Fin n → ℤ := fun j => ((Finset.univ.filter fun b => (w b).re < (w j).re).card : ℤ)
  have hlt : ∀ a b, (w b).re < (w a).re → c b < c a := by
    intro a b hab
    have hsub : (Finset.univ.filter fun i => (w i).re < (w b).re) ⊂
        (Finset.univ.filter fun i => (w i).re < (w a).re) := by
      refine (Finset.ssubset_iff_of_subset fun i hi => ?_).2 ⟨b, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.trans hab
      · simp [hab]
      · simp
    have := Finset.card_lt_card hsub
    simp only [c]
    exact_mod_cast this
  have hiff : ∀ a b, c b < c a ↔ (w b).re < (w a).re := by
    intro a b
    refine ⟨fun h => ?_, hlt a b⟩
    by_contra hn
    have hn := not_lt.1 hn
    rcases hn.lt_or_eq with h' | h'
    · exact lt_asymm h (hlt b a h')
    · have hab : a = b := hw h'
      subst hab
      exact lt_irrefl _ h
  refine ⟨c, fun a b hab => ?_, hiff⟩
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (hw h)) with h | h
  · exact ne_of_lt (hlt b a h) hab
  · exact ne_of_gt (hlt a b h) hab

/-! ## Coordinates on the Harish-Chandra module of a Harris matrix realization -/

section Coordinates

universe h

open Bridge

variable {n : ℕ}

local notation "R₀" => (clozelNoncompactUnitary n).zeroReductive
  (clozelNoncompactUnitary_isInnerType n)
local notation "𝔱" => harrisDiagonalCartan n
local notation "𝔨" => harrisUnitaryCompactLie n Unit ()
local notation "Vfin " T:max =>
  (FiniteVectors.subrepresentation
    (harrisMatrixCompactAction n Unit () (HarrisMatrixRealRepresentation.action T))).toSubmodule
local notation "HC " T:max => harishChandraSpace (R₀) (harrisMatrixZeroRepresentation T).toFrechet

/-- An element `X` of `𝔱` goes to `Σ_a X_aa E_aa` in `𝔤𝔩_n(ℂ)`. -/
theorem harrisZeroLieHom_one_tmul_eq_sum (X : 𝔱) :
    harrisZeroLieHom n ((1 : ℂ) ⊗ₜ[ℝ] (X : (R₀).lieAlgebra)) =
      ∑ a, harrisDiagonalMatrix n X a a • harrisRootVector () a a := by
  rw [harrisZeroLieHom_one_tmul]
  apply HarrisUnitaryLieAlgebra.ext
  have hm : ∀ f : Fin n → HarrisUnitaryLieAlgebra n Unit,
      (∑ a, f a).matrices = ∑ a, (f a).matrices := fun f =>
    map_sum (AddMonoidHom.mk' HarrisUnitaryLieAlgebra.matrices HarrisUnitaryLieAlgebra.matrices_add)
      f Finset.univ
  rw [hm]
  funext i
  cases i
  ext p q
  show harrisDiagonalMatrix n X p q = _
  simp only [HarrisUnitaryLieAlgebra.matrices_smul, harrisRootVector,
    HarrisUnitaryLieAlgebra.matrices_mk, Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  by_cases hpq : p = q
  · subst hpq
    simp
  · rw [isDiag_harrisDiagonalMatrix n X hpq]
    refine (Finset.sum_eq_zero fun a _ => ?_).symm
    rw [ite_eq_right fun h => hpq (h.1.symm.trans h.2)]

set_option maxHeartbeats 1600000 in
/-- The identification of the Harish-Chandra space with the finite vectors intertwines the Lie
actions. -/
theorem harrisZeroHarishChandraEquiv_harrisZeroLieAction
    (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) (Y : (R₀).complexLieAlgebra)
    (x : HC T) :
    harrisZeroHarishChandraEquiv T (harrisZeroLieAction T Y x) =
      T.lie (harrisZeroLieHom n Y) (harrisZeroHarishChandraEquiv T x) :=
  Subtype.ext (coe_harrisZeroLieAction_apply T Y x)

set_option maxHeartbeats 1600000 in
/-- **The Lie action of a Harish-Chandra module of `T` is `harrisZeroLieAction T`**: it is
determined on the elements `1 ⊗ X` by the derivative of the representation. -/
theorem eq_harrisZeroLieAction_of_isHarishChandraModuleOf
    (T : HarrisMatrixRealRepresentation.{0, h} n Unit ())
    {ρ : Representation ℂ (R₀).maximalCompact (HC T)}
    {dπ : (R₀).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (HC T)}
    (hHC : IsHarishChandraModuleOf (R₀) (harrisMatrixZeroRepresentation T).toFrechet ρ dπ) :
    dπ = harrisZeroLieAction T := by
  have h1 : ∀ X : (R₀).lieAlgebra,
      dπ ((1 : ℂ) ⊗ₜ[ℝ] X) = harrisZeroLieAction T ((1 : ℂ) ⊗ₜ[ℝ] X) :=
    fun X => LinearMap.ext fun x => Subtype.ext ((hHC.2.1 X x).trans
      ((isHarishChandraModuleOf_harrisZero T).2.1 X x).symm)
  refine LieHom.ext fun Y => ?_
  obtain ⟨X₁, X₂, rfl⟩ := exists_eq_one_tmul_add_I_tmul (𝔩 := (R₀).lieAlgebra) Y
  have hI : (Complex.I ⊗ₜ[ℝ] X₂ : (R₀).complexLieAlgebra) =
      Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] X₂) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hI]
  simp only [map_add, map_smul, h1]

set_option maxHeartbeats 1600000 in
/-- The `𝔱`-weight condition in coordinates: `1 ⊗ X` acts by the diagonal form of `wt` for all
`X ∈ 𝔱` exactly when each `E_aa` acts by `wt_a` on the corresponding finite vector. -/
theorem harris_weight_iff (T : HarrisMatrixRealRepresentation.{0, h} n Unit ())
    (wt : Fin n → ℂ) (x : HC T) :
    (∀ X : 𝔱, harrisZeroLieAction T ((1 : ℂ) ⊗ₜ[ℝ] (X : (R₀).lieAlgebra)) x =
        harrisDiagonalForm n wt X • x) ↔
      ∀ a, T.lie (harrisRootVector () a a) (harrisZeroHarishChandraEquiv T x) =
        wt a • harrisZeroHarishChandraEquiv T x := by
  have hE : ∀ X : 𝔱, harrisZeroHarishChandraEquiv T
      (harrisZeroLieAction T ((1 : ℂ) ⊗ₜ[ℝ] (X : (R₀).lieAlgebra)) x) =
        ∑ a, harrisDiagonalMatrix n X a a •
          T.lie (harrisRootVector () a a) (harrisZeroHarishChandraEquiv T x) := by
    intro X
    rw [harrisZeroHarishChandraEquiv_harrisZeroLieAction, harrisZeroLieHom_one_tmul_eq_sum,
      map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply]
  constructor
  · intro h a
    have h1 := congrArg (harrisZeroHarishChandraEquiv T) (h (harrisDiagonalElement n (Pi.single a 1)))
    rw [hE, map_smul, harrisDiagonalForm_apply] at h1
    simp only [harrisDiagonalMatrix_single, ite_smul, zero_smul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
    rw [mul_comm, ← smul_smul] at h1
    exact smul_right_injective _ Complex.I_ne_zero h1
  · intro h X
    apply (harrisZeroHarishChandraEquiv T).injective
    rw [hE, map_smul, harrisDiagonalForm_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h a, smul_smul, mul_comm]

set_option maxHeartbeats 1600000 in
/-- The root condition in coordinates: the root spaces of the compact roots positive on the
diagonal form of `w` kill a vector exactly when the compact `E_ab` with `c b < c a` kill the
corresponding finite vector, for a grading `c` ordered like `Re w`. -/
theorem harris_rootKernel_iff {w : Fin n → ℂ} {c : Fin n → ℤ}
    (hcw : ∀ a b, c b < c a ↔ (w b).re < (w a).re)
    (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) (x : HC T) :
    (∀ α ∈ {α ∈ (R₀).positiveRootsOfForm 𝔱 (harrisDiagonalForm n w) | (R₀).IsCompactRoot 𝔱 α},
        ∀ Y ∈ (R₀).rootSpace 𝔱 α, harrisZeroLieAction T Y x = 0) ↔
      ∀ a b, c b < c a → harrisRootVector () a b ∈ 𝔨 →
        T.lie (harrisRootVector () a b) (harrisZeroHarishChandraEquiv T x) = 0 := by
  rw [compactPositiveRoots_harrisDiagonalForm]
  constructor
  · intro h a b hab hk
    have hne : a ≠ b := fun h' => lt_irrefl _ (h' ▸ hab)
    have h1 := h _ ⟨(a, b), by simp [(hcw a b).1 hab, hk], rfl⟩
      ((harrisZeroLieEquiv n).symm (harrisRootVector () a b))
      ((mem_rootSpace_harrisDiagonalRoot_iff n hne).2
        ⟨1, by rw [one_smul, harrisZeroLieHom_symm_harrisRootVector]⟩)
    have h2 := congrArg (harrisZeroHarishChandraEquiv T) h1
    rwa [harrisZeroHarishChandraEquiv_harrisZeroLieAction, harrisZeroLieHom_symm_harrisRootVector,
      map_zero] at h2
  · rintro h α ⟨⟨a, b⟩, hp, rfl⟩ Y hY
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
    have hne : a ≠ b := fun h' => lt_irrefl _ (h' ▸ hp.1)
    obtain ⟨z, hz⟩ := (mem_rootSpace_harrisDiagonalRoot_iff n hne).1 hY
    apply (harrisZeroHarishChandraEquiv T).injective
    rw [harrisZeroHarishChandraEquiv_harrisZeroLieAction, hz, map_smul, LinearMap.smul_apply,
      h a b ((hcw a b).2 hp.1) hp.2, smul_zero, map_zero]

set_option maxHeartbeats 1600000 in
/-- The compact highest weight condition of the diagonal form of `wt` is the defining condition
of `harrisDistinguishedCompactHighestWeightSpace T c wt` on the corresponding finite vector. -/
theorem harris_mem_iff {w : Fin n → ℂ} {c : Fin n → ℤ}
    (hcw : ∀ a b, c b < c a ↔ (w b).re < (w a).re)
    (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) (wt : Fin n → ℂ) (x : HC T) :
    ((∀ X : 𝔱, harrisZeroLieAction T ((1 : ℂ) ⊗ₜ[ℝ] (X : (R₀).lieAlgebra)) x =
        harrisDiagonalForm n wt X • x) ∧
      ∀ α ∈ {α ∈ (R₀).positiveRootsOfForm 𝔱 (harrisDiagonalForm n w) | (R₀).IsCompactRoot 𝔱 α},
        ∀ Y ∈ (R₀).rootSpace 𝔱 α, harrisZeroLieAction T Y x = 0) ↔
      harrisZeroHarishChandraEquiv T x ∈ harrisDistinguishedCompactHighestWeightSpace T c wt := by
  rw [harris_weight_iff, harris_rootKernel_iff hcw]
  exact And.comm

set_option maxHeartbeats 1600000 in
open Classical in
/-- **The lowest weight in coordinates.** If `w = ν + ρ_c` for a grading `c` ordered like `Re w`,
then `λ + ρ - 2ρ_k` for the diagonal form `λ` of `w` is the diagonal form of `ν + 2ρ_n`, with
`2ρ_n = harrisPositiveNoncompactRootSum`. -/
theorem harris_low_eq {w ν : Fin n → ℂ} {c : Fin n → ℤ}
    (hcw : ∀ a b, c b < c a ↔ (w b).re < (w a).re) (hw : w = ν + gradingRho c) :
    harrisDiagonalForm n w +
        RealReductiveGroup.rho ((R₀).positiveRootsOfForm 𝔱 (harrisDiagonalForm n w)) -
        (2 : ℝ) • RealReductiveGroup.rho
          {α ∈ (R₀).positiveRootsOfForm 𝔱 (harrisDiagonalForm n w) | (R₀).IsCompactRoot 𝔱 α} =
      harrisDiagonalForm n
        (fun j => ν j + (harrisPositiveNoncompactRootSum () (fun _ => c) () j : ℂ)) := by
  rw [harris_rho_positiveRootsOfForm hcw, compactPositiveRoots_harrisDiagonalForm,
    rho_image_harrisDiagonalRoot n _ fun p hp h => ?_]
  · have h2 : ∀ f : 𝔱 →ₗ[ℝ] ℂ, (2 : ℝ) • f = (2 : ℂ) • f := fun f => LinearMap.ext fun X => by
      simp only [LinearMap.smul_apply, Complex.real_smul, Complex.ofReal_ofNat, smul_eq_mul]
    rw [h2, ← map_smul, ← map_add, ← map_sub]
    congr 1
    funext j
    have hwj : w j = ν j + gradingRho c j := congrFun hw j
    have hsum : ∀ x y : ℂ, 2⁻¹ * x + 2⁻¹ * x - 2 * (2⁻¹ * y) = x - y := fun x y => by ring
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hwj, gradingRho,
      Finset.sum_apply, Pi.single_apply, add_assoc, add_sub_assoc]
    rw [← add_sub_assoc, hsum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    simp only [harrisPositiveNoncompactRootSum, Int.cast_sum, Int.cast_ite, Int.cast_sub,
      Int.cast_one, Int.cast_zero]
    rw [← Fintype.sum_prod_type']
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [← hcw p.1 p.2]
    by_cases h1 : c p.2 < c p.1 <;> by_cases h2 : harrisRootVector () p.1 p.2 ∈ 𝔨 <;>
      simp [h1, h2]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [h] at hp
    exact lt_irrefl _ hp.1

set_option maxHeartbeats 1600000 in
/-- A list of roots positive on the diagonal form of `w` sums to the diagonal form of
`Σ_{a,b} N_ab (e_a - e_b)` for counts `N` supported on the pairs with `c b < c a`. -/
theorem harris_exists_counts {w : Fin n → ℂ} {c : Fin n → ℤ}
    (hcw : ∀ a b, c b < c a ↔ (w b).re < (w a).re) (roots : List (𝔱 →ₗ[ℝ] ℂ))
    (hroots : ∀ α ∈ roots, α ∈ (R₀).positiveRootsOfForm 𝔱 (harrisDiagonalForm n w)) :
    ∃ N : Fin n → Fin n → ℕ, (∀ a b, c a ≤ c b → N a b = 0) ∧
      roots.sum = harrisDiagonalForm n (fun j => ∑ a, ∑ b, (N a b : ℂ) *
        ((if j = a then 1 else 0) - (if j = b then 1 else 0))) := by
  induction roots with
  | nil =>
    refine ⟨0, fun _ _ _ => rfl, ?_⟩
    simp only [List.sum_nil, Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero]
    exact ((harrisDiagonalForm n).map_zero).symm
  | cons α l ih =>
    obtain ⟨N, hN, hsum⟩ := ih fun β hβ => hroots β (by simp [hβ])
    obtain ⟨a, b, hab, rfl⟩ := (mem_positiveRootsOfForm_harrisDiagonalForm n w α).1
      (hroots α (by simp))
    refine ⟨fun p q => N p q + if p = a ∧ q = b then 1 else 0, fun p q hpq => ?_, ?_⟩
    · show N p q + _ = 0
      rw [hN p q hpq, zero_add, ite_eq_right]
      rintro ⟨rfl, rfl⟩
      exact absurd hpq (not_le.2 ((hcw p q).2 hab))
    · rw [List.sum_cons, hsum, harrisDiagonalRoot, ← (harrisDiagonalForm n).map_add]
      congr 1
      funext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, Nat.cast_add, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        ite_and]
      have hab' : ∀ f : Fin n → Fin n → ℂ,
          (∑ x, ∑ y, if x = a then if y = b then f x y else 0 else 0) = f a b := by
        intro f
        rw [Fintype.sum_eq_single a fun x hx => by simp [hx]]
        simp
      simp only [hab']
      ring

universe a

variable (n) in
/-- **The distinguished lowest compact type from the general discrete-series statements.** For
`U(n - 1, 1)`, the general lowest `K`-type statement (Borel–Wallach II.5.2,
`DiscreteSeriesLowestKTypeStatement`) and Harish-Chandra's parametrization of the discrete series
(`DiscreteSeriesParametrizationStatement`) imply the distinguished-place statement
`HarrisDistinguishedDiscreteSeriesLowestKTypeStatement`. -/
def HarrisDistinguishedLowestKTypeFromGeneralStatement : Prop :=
  DiscreteSeriesLowestKTypeStatement.{0, 0, h} (clozelNoncompactUnitary n) →
    DiscreteSeriesParametrizationStatement.{0, 0, h} (clozelNoncompactUnitary n) →
      HarrisDistinguishedDiscreteSeriesLowestKTypeStatement.{a, h} n

set_option maxHeartbeats 1600000 in
theorem harrisDistinguishedDiscreteSeriesLowestKType_of_general :
    HarrisDistinguishedLowestKTypeFromGeneralStatement.{h, a} n := by
  intro hLow hPar T μ hμ hDS V _ _ _ _ ξ hξ
  let _ : MeasurableSpace (R₀).zeroGroup := borel _
  have _ : BorelSpace (R₀).zeroGroup := ⟨rfl⟩
  have hμ' := isHaarMeasure_map_harrisZeroGroupEquiv n μ
  have hconn := connectedSpace_harrisMatrixNoncompactUnitary_zeroGroup n
  obtain ⟨h1, -, -, h4, -⟩ := hPar (clozelNoncompactUnitary_isInnerType n) hconn
    (μ.map (harrisZeroGroupEquiv n)) hμ' 𝔱 (isCompactCartan_harrisDiagonalCartan n)
  obtain ⟨lam, ⟨-, hreg⟩, hpar⟩ := h1 (harrisMatrixZeroRepresentation T)
    (harrisMatrixZeroRepresentation_isIrreducible T)
    (isDiscreteSeries_harrisMatrixZeroRepresentation T μ hDS)
  obtain ⟨w, rfl⟩ : ∃ w, harrisDiagonalForm n w = lam := ⟨_, (eq_harrisDiagonalForm n lam).symm⟩
  obtain ⟨ρ, dπ, χ, hHC, hχ, hT⟩ := h4 _ _ hpar
  obtain rfl := eq_harrisZeroLieAction_of_isHarishChandraModuleOf T hHC
  obtain ⟨c, hc, hcw⟩ :=
    exists_grading_of_injective_re ((isRegularParameter_harrisDiagonalForm_iff n w).1 hreg)
  obtain ⟨hfin, hwts⟩ := hLow (clozelNoncompactUnitary_isInnerType n) hconn
    (μ.map (harrisZeroGroupEquiv n)) hμ' 𝔱 _ _ hpar ρ _ hHC
  have : Nontrivial (Vfin T) := by
    obtain ⟨y, z, hyz⟩ := (Module.nontrivial_of_finrank_eq_succ hfin).exists_pair_ne
    have : Nontrivial (HC T) := ⟨⟨Subtype.val y, Subtype.val z, fun h => hyz (Subtype.ext h)⟩⟩
    exact (harrisZeroHarishChandraEquiv T).symm.toEquiv.nontrivial
  refine ⟨c, hc, fun v ν hv => ?_⟩
  have hw := harrisDiagonalForm_eq_add_gradingRho T w χ hχ hT ξ hξ hc hcw hv
  refine ⟨Eq.trans ?_ hfin, fun wt x hx0 hx => ?_⟩
  · symm
    refine finrank_eq_of_forall_mem_iff (harrisZeroHarishChandraEquiv T) fun y => ?_
    refine (RealReductiveGroup.mem_weight_inf_rootKernel_iff (R₀) 𝔱
      {α ∈ (R₀).positiveRootsOfForm 𝔱 (harrisDiagonalForm n w) | (R₀).IsCompactRoot 𝔱 α}
      (harrisZeroLieAction T)
      (harrisDiagonalForm n w +
        RealReductiveGroup.rho ((R₀).positiveRootsOfForm 𝔱 (harrisDiagonalForm n w)) -
        (2 : ℝ) • RealReductiveGroup.rho
          {α ∈ (R₀).positiveRootsOfForm 𝔱 (harrisDiagonalForm n w) | (R₀).IsCompactRoot 𝔱 α})
      y).trans ?_
    rw [harris_low_eq hcw hw]
    exact harris_mem_iff hcw T _ y
  · have hmem : (harrisZeroHarishChandraEquiv T).symm x ∈ _ :=
      (RealReductiveGroup.mem_weight_inf_rootKernel_iff (R₀) 𝔱
        {α ∈ (R₀).positiveRootsOfForm 𝔱 (harrisDiagonalForm n w) | (R₀).IsCompactRoot 𝔱 α}
        (harrisZeroLieAction T) (harrisDiagonalForm n wt) _).2
        ((harris_mem_iff hcw T wt _).2 (by rwa [LinearEquiv.apply_symm_apply]))
    obtain ⟨roots, hroots, hsum⟩ := hwts (harrisDiagonalForm n wt)
      ((Submodule.ne_bot_iff _).2 ⟨_, hmem, (LinearEquiv.map_ne_zero_iff _).2 hx0⟩)
    obtain ⟨N, hN0, hN⟩ := harris_exists_counts hcw roots hroots
    refine ⟨N, hN0, fun j => ?_⟩
    have hsum' : harrisDiagonalForm n wt =
        harrisDiagonalForm n (fun j => ν j + (harrisPositiveNoncompactRootSum () (fun _ => c) () j : ℂ)) +
          harrisDiagonalForm n (fun j => ∑ a, ∑ b, (N a b : ℂ) *
            ((if j = a then 1 else 0) - (if j = b then 1 else 0))) := by
      rw [← harris_low_eq hcw hw, ← hN]
      exact hsum
    rw [← map_add] at hsum'
    have hj := congrFun (harrisDiagonalForm_injective n hsum') j
    simp only [Pi.add_apply] at hj
    exact hj

end Coordinates

end Langlands.RealReductive
