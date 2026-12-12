import Langlands.Representation.RealReductive.ConjugationAverageSchwartzStatement
import Langlands.Geometry.Manifold.SmoothGroupParametricIntegral
import Langlands.Geometry.Manifold.LinearLieGroup.AdjointHaar
import Langlands.Representation.RealReductive.CartanDecompositionProof
import Langlands.Representation.RealReductive.CartanLengthGeometry
import Langlands.Representation.RealReductive.SphericalFunctionProduct

/-!
# The `K`-conjugation average on the Schwartz space: proof

This file proves `ConjugationAverageSchwartzStatement`: the average
`f̄(x) = ∫_K f(k x k⁻¹) dk` (Wallach 1988, 7.4.4 (1), printed p. 245) maps the Harish-Chandra
Schwartz space `𝒞(⁰G)` into itself, and each Schwartz seminorm of `f̄` is bounded by a finite
sum of Schwartz seminorms of `f`.

The proof has four steps.

* Conjugation and invariant derivatives. With `zeroConj k x = k x k⁻¹` and the adjoint action
  `zeroAd k X = k X k⁻¹` on `Lie(⁰G)`, a left or right invariant derivative of `F ∘ zeroConj k`
  along `X` is the derivative of `F` along `zeroAd k X`, composed with `zeroConj k`
  (`mixedInvariantDerivative_comp_zeroConj`).
* Expansion in a basis. Invariant derivatives of a smooth function are linear in the direction
  (`leftInvariantDerivative_basis`, `rightInvariantDerivative_basis`), so a word of conjugated
  derivatives expands as `Σ_i c_i(k) • D_i F` with fixed words `D_i` and continuous coefficients
  `c_i` (`exists_expansion`).
* Differentiation under the integral over `K`. A family of functions on `⁰G` indexed by `K` whose
  iterated left invariant derivatives are smooth and jointly continuous on `K × ⁰G`
  (`IsSmoothKFamily`) integrates to a smooth function whose invariant derivatives are the
  integrals of the derivatives (`IsSmoothKFamily.integral`). The proof transports the family to
  the closed subgroup `H` of `𝔸ˣ` that is the image of `⁰G`, a Lie group on which
  `contMDiff_integral_of_dominated_invariantDerivatives` applies; the domination comes from joint
  continuity and the local compactness of `H`.
* The seminorm bound. `σ` and `Ξ` are invariant under conjugation by `K`
  (`cartanLength_zeroConj`, `sphericalXi_zeroConj`), so the pointwise bound of each `D_i f` by its
  seminorm transfers to the conjugates, and integrating over the probability space `K` gives
  `ν_{left, right, r}(f̄) ≤ Σ_i M_i ν_{D_i, r}(f)` with `M_i = sup_K |c_i|`
  (`exists_seminorm_bound`).
-/

noncomputable section

open MeasureTheory Filter Topology Langlands.LinearLieGroup
open scoped ContDiff ENNReal NNReal Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open private zeroToUnits zeroExpStructure zeroRangeEquiv contMDiff_comp_zeroRangeEquiv_symm
  smoothFunctionSubmodule leftInvariantOperator rightInvariantOperator coe_leftInvariantOperator
  coe_rightInvariantOperator from Langlands.Representation.RealReductive.Schwartz

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-! ### Conjugation and the adjoint action on `⁰G` -/

/-- Conjugation `x ↦ g x g⁻¹` of `⁰G` by `g ∈ ⁰G`. -/
def zeroConj (g x : R.zeroGroup) : R.zeroGroup := g * x * g⁻¹

/-- The adjoint action of `g ∈ ⁰G` on `Lie(⁰G)`: `X ↦ g X g⁻¹` in `𝔸`. -/
def zeroAd (g : R.zeroGroup) : R.zeroGroupLieAlgebra ≃ₗ[ℝ] R.zeroGroupLieAlgebra :=
  (zeroExpStructure R).adjoint (zeroRangeEquiv R g)

theorem coe_zeroAd (g : R.zeroGroup) (X : R.zeroGroupLieAlgebra) :
    (R.zeroAd g X : 𝔸) = ((R.toUnits (g : G) : 𝔸ˣ) : 𝔸) * (X : 𝔸) *
      (((R.toUnits (g : G))⁻¹ : 𝔸ˣ) : 𝔸) :=
  rfl

theorem zeroRangeEquiv_zeroGroupExp (X : R.zeroGroupLieAlgebra) :
    zeroRangeEquiv R (R.zeroGroupExp X) = (zeroExpStructure R).expG X := by
  simp [zeroGroupExp]

theorem zeroGroupExp_zeroAd (g : R.zeroGroup) (X : R.zeroGroupLieAlgebra) :
    R.zeroGroupExp (R.zeroAd g X) = g * R.zeroGroupExp X * g⁻¹ := by
  apply (zeroRangeEquiv R).injective
  rw [zeroRangeEquiv_zeroGroupExp, map_mul, map_mul, map_inv, zeroRangeEquiv_zeroGroupExp]
  apply Subtype.ext
  apply Units.ext
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  simp only [IsExpLieAlgebra.coe_expG, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
  rw [zeroAd, IsExpLieAlgebra.adjoint_val, NormedSpace.exp_units_conj]

theorem zeroGroupExp_smul_zeroAd (g : R.zeroGroup) (X : R.zeroGroupLieAlgebra) (t : ℝ) :
    R.zeroGroupExp (t • R.zeroAd g X) = g * R.zeroGroupExp (t • X) * g⁻¹ := by
  rw [← map_smul, zeroGroupExp_zeroAd]

/-! ### Invariant derivatives and conjugation -/

theorem leftInvariantDerivative_comp_zeroConj (k : R.zeroGroup) (X : R.zeroGroupLieAlgebra)
    (F : R.zeroGroup → ℂ) :
    R.leftInvariantDerivative X (F ∘ R.zeroConj k) =
      R.leftInvariantDerivative (R.zeroAd k X) F ∘ R.zeroConj k := by
  funext g
  simp only [leftInvariantDerivative, Function.comp_apply]
  congr 1
  funext t
  rw [zeroGroupExp_smul_zeroAd]
  simp only [zeroConj]
  congr 1
  group

theorem rightInvariantDerivative_comp_zeroConj (k : R.zeroGroup) (X : R.zeroGroupLieAlgebra)
    (F : R.zeroGroup → ℂ) :
    R.rightInvariantDerivative X (F ∘ R.zeroConj k) =
      R.rightInvariantDerivative (R.zeroAd k X) F ∘ R.zeroConj k := by
  funext g
  simp only [rightInvariantDerivative, Function.comp_apply]
  congr 1
  funext t
  rw [zeroGroupExp_smul_zeroAd]
  simp only [zeroConj]
  congr 1
  group

/-- A right invariant derivative at `g` is the left invariant derivative along `Ad(g⁻¹) X`. -/
theorem rightInvariantDerivative_eq_left (X : R.zeroGroupLieAlgebra) (F : R.zeroGroup → ℂ)
    (g : R.zeroGroup) :
    R.rightInvariantDerivative X F g = R.leftInvariantDerivative (R.zeroAd g⁻¹ X) F g := by
  simp only [rightInvariantDerivative, leftInvariantDerivative]
  congr 1
  funext t
  rw [zeroGroupExp_smul_zeroAd]
  congr 1
  group

/-- Mixed invariant derivatives of `F ∘ zeroConj k` are those of `F` along the conjugated words,
composed with `zeroConj k`. -/
theorem mixedInvariantDerivative_comp_zeroConj (k : R.zeroGroup)
    (left right : List R.zeroGroupLieAlgebra) (F : R.zeroGroup → ℂ) :
    R.mixedInvariantDerivative left right (F ∘ R.zeroConj k) =
      R.mixedInvariantDerivative (left.map (R.zeroAd k)) (right.map (R.zeroAd k)) F ∘
        R.zeroConj k := by
  induction left with
  | nil =>
    induction right with
    | nil => rfl
    | cons X right ih =>
      simp only [mixedInvariantDerivative, List.foldr_nil, List.foldr_cons, List.map_cons,
        List.map_nil] at ih ⊢
      rw [ih, rightInvariantDerivative_comp_zeroConj]
  | cons X left ih =>
    simp only [mixedInvariantDerivative, List.foldr_cons, List.map_cons] at ih ⊢
    rw [ih, leftInvariantDerivative_comp_zeroConj]

/-! ### Linearity in the direction -/

set_option synthInstance.maxHeartbeats 200000

theorem leftInvariantDerivative_eq_fderiv {F : R.zeroGroup → ℂ} (hF : R.IsSmoothOnZeroGroup F)
    (X : R.zeroGroupLieAlgebra) (g : R.zeroGroup) :
    R.leftInvariantDerivative X F g =
      fderiv ℝ (fun Y : R.zeroGroupLieAlgebra => F (g * R.zeroGroupExp Y)) 0 X := by
  have hd : DifferentiableAt ℝ (fun Y : R.zeroGroupLieAlgebra => F (g * R.zeroGroupExp Y)) 0 :=
    (hF g).differentiableAt (by simp)
  have hc : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const X
  exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)).deriv

theorem leftInvariantDerivative_basis {F : R.zeroGroup → ℂ} (hF : R.IsSmoothOnZeroGroup F)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ R.zeroGroupLieAlgebra)
    (X : R.zeroGroupLieAlgebra) :
    R.leftInvariantDerivative X F =
      ∑ i, ((b.repr X i : ℝ) : ℂ) • R.leftInvariantDerivative (b i) F := by
  funext g
  rw [Finset.sum_apply]
  simp only [leftInvariantDerivative_eq_fderiv R hF, Pi.smul_apply]
  conv_lhs => rw [← b.sum_repr X]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Complex.real_smul]
  rfl

theorem rightInvariantDerivative_basis {F : R.zeroGroup → ℂ} (hF : R.IsSmoothOnZeroGroup F)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ R.zeroGroupLieAlgebra)
    (X : R.zeroGroupLieAlgebra) :
    R.rightInvariantDerivative X F =
      ∑ i, ((b.repr X i : ℝ) : ℂ) • R.rightInvariantDerivative (b i) F := by
  funext g
  rw [Finset.sum_apply]
  simp only [rightInvariantDerivative_eq_left, leftInvariantDerivative_eq_fderiv R hF,
    Pi.smul_apply]
  conv_lhs => rw [← b.sum_repr X]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, Complex.real_smul]
  rfl

/-! ### Smoothness -/

theorem IsSmoothOnZeroGroup.comp_zeroConj {F : R.zeroGroup → ℂ} (hF : R.IsSmoothOnZeroGroup F)
    (k : R.zeroGroup) : R.IsSmoothOnZeroGroup (F ∘ R.zeroConj k) := by
  intro g
  have h1 : (fun X : R.zeroGroupLieAlgebra => (F ∘ R.zeroConj k) (g * R.zeroGroupExp X)) =
      (fun Y : R.zeroGroupLieAlgebra => F (R.zeroConj k g * R.zeroGroupExp Y)) ∘
        (R.zeroAd k : R.zeroGroupLieAlgebra →ₗ[ℝ] R.zeroGroupLieAlgebra) := by
    funext X
    simp only [Function.comp_apply, LinearEquiv.coe_coe, zeroGroupExp_zeroAd, zeroConj]
    congr 1
    group
  rw [h1]
  have hL : ContDiffAt ℝ ∞ (R.zeroAd k : R.zeroGroupLieAlgebra →ₗ[ℝ] R.zeroGroupLieAlgebra) 0 :=
    (LinearMap.toContinuousLinearMap
      (R.zeroAd k : R.zeroGroupLieAlgebra →ₗ[ℝ] R.zeroGroupLieAlgebra)).contDiff.contDiffAt
  exact ContDiffAt.comp (0 : R.zeroGroupLieAlgebra) (by simpa using hF (R.zeroConj k g)) hL

theorem IsSmoothOnZeroGroup.leftInvariantDerivative {F : R.zeroGroup → ℂ}
    (hF : R.IsSmoothOnZeroGroup F) (X : R.zeroGroupLieAlgebra) :
    R.IsSmoothOnZeroGroup (R.leftInvariantDerivative X F) := by
  have h := (leftInvariantOperator R X ⟨F, hF⟩).2
  rwa [coe_leftInvariantOperator] at h

theorem IsSmoothOnZeroGroup.rightInvariantDerivative {F : R.zeroGroup → ℂ}
    (hF : R.IsSmoothOnZeroGroup F) (X : R.zeroGroupLieAlgebra) :
    R.IsSmoothOnZeroGroup (R.rightInvariantDerivative X F) := by
  have h := (rightInvariantOperator R X ⟨F, hF⟩).2
  rwa [coe_rightInvariantOperator] at h

theorem IsSmoothOnZeroGroup.foldr_right {F : R.zeroGroup → ℂ}
    (hF : R.IsSmoothOnZeroGroup F) (right : List R.zeroGroupLieAlgebra) :
    R.IsSmoothOnZeroGroup (right.foldr R.rightInvariantDerivative F) := by
  induction right with
  | nil => exact hF
  | cons X right ih => exact ih.rightInvariantDerivative R X

theorem IsSmoothOnZeroGroup.foldr_left {F : R.zeroGroup → ℂ}
    (hF : R.IsSmoothOnZeroGroup F) (left : List R.zeroGroupLieAlgebra) :
    R.IsSmoothOnZeroGroup (left.foldr R.leftInvariantDerivative F) := by
  induction left with
  | nil => exact hF
  | cons X left ih => exact ih.leftInvariantDerivative R X

theorem IsSmoothOnZeroGroup.mixedInvariantDerivative {F : R.zeroGroup → ℂ}
    (hF : R.IsSmoothOnZeroGroup F) (left right : List R.zeroGroupLieAlgebra) :
    R.IsSmoothOnZeroGroup (R.mixedInvariantDerivative left right F) :=
  (hF.foldr_right R right).foldr_left R left

theorem IsSmoothOnZeroGroup.sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    {F : ι → R.zeroGroup → ℂ} (hF : ∀ i, R.IsSmoothOnZeroGroup (F i)) :
    R.IsSmoothOnZeroGroup (∑ i ∈ s, c i • F i) := by
  intro g
  have : (fun X : R.zeroGroupLieAlgebra => (∑ i ∈ s, c i • F i) (g * R.zeroGroupExp X)) =
      fun X => ∑ i ∈ s, c i • F i (g * R.zeroGroupExp X) := by
    funext X; simp [Finset.sum_apply]
  rw [this]
  exact ContDiffAt.sum fun i _ => (hF i g).const_smul (c i)

/-- On smooth functions, invariant derivatives commute with finite linear combinations. -/
theorem leftInvariantDerivative_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    {F : ι → R.zeroGroup → ℂ} (hF : ∀ i, R.IsSmoothOnZeroGroup (F i))
    (X : R.zeroGroupLieAlgebra) :
    R.leftInvariantDerivative X (∑ i ∈ s, c i • F i) =
      ∑ i ∈ s, c i • R.leftInvariantDerivative X (F i) := by
  let Fs : ι → smoothFunctionSubmodule R := fun i => ⟨F i, hF i⟩
  have h1 : (∑ i ∈ s, c i • F i) = ((∑ i ∈ s, c i • Fs i : smoothFunctionSubmodule R) :
      R.zeroGroup → ℂ) := by
    simp [Fs]
  have h2 := coe_leftInvariantOperator R X (∑ i ∈ s, c i • Fs i)
  rw [h1, ← h2, map_sum]
  simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coe_leftInvariantOperator]

theorem rightInvariantDerivative_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    {F : ι → R.zeroGroup → ℂ} (hF : ∀ i, R.IsSmoothOnZeroGroup (F i))
    (X : R.zeroGroupLieAlgebra) :
    R.rightInvariantDerivative X (∑ i ∈ s, c i • F i) =
      ∑ i ∈ s, c i • R.rightInvariantDerivative X (F i) := by
  let Fs : ι → smoothFunctionSubmodule R := fun i => ⟨F i, hF i⟩
  have h1 : (∑ i ∈ s, c i • F i) = ((∑ i ∈ s, c i • Fs i : smoothFunctionSubmodule R) :
      R.zeroGroup → ℂ) := by
    simp [Fs]
  have h2 := coe_rightInvariantOperator R X (∑ i ∈ s, c i • Fs i)
  rw [h1, ← h2, map_sum]
  simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coe_rightInvariantOperator]

/-! ### Transfer to the closed linear group `H = range (⁰G → 𝔸ˣ)` -/

theorem IsSmoothOnZeroGroup.continuous {F : R.zeroGroup → ℂ} (hF : R.IsSmoothOnZeroGroup F) :
    Continuous F := by
  let := (zeroExpStructure R).chartedSpace
  have h := (contMDiff_comp_zeroRangeEquiv_symm R hF).continuous
  have : F = (F ∘ (zeroRangeEquiv R).symm) ∘ zeroRangeEquiv R := by
    funext g; simp
  rw [this]
  exact h.comp (zeroRangeEquiv R).continuous

theorem isSmoothOnZeroGroup_of_contMDiff_range {u : zeroToUnits R |>.range → ℂ}
    (hu : letI := (zeroExpStructure R).chartedSpace
      ContMDiff 𝓘(ℝ, R.zeroGroupLieAlgebra) 𝓘(ℝ, ℂ) ∞ u) :
    R.IsSmoothOnZeroGroup (u ∘ zeroRangeEquiv R) := by
  let := (zeroExpStructure R).chartedSpace
  intro g
  have h := (zeroExpStructure R).contMDiffAt_iff_expG.mp (hu (zeroRangeEquiv R g))
  simpa only [Function.comp_apply, map_mul, zeroRangeEquiv_zeroGroupExp] using h

theorem groupDirectionalValue_range {u : zeroToUnits R |>.range → ℂ}
    (hu : letI := (zeroExpStructure R).chartedSpace
      ContMDiff 𝓘(ℝ, R.zeroGroupLieAlgebra) 𝓘(ℝ, ℂ) ∞ u)
    (X : R.zeroGroupLieAlgebra) (g : R.zeroGroup) :
    letI := (zeroExpStructure R).chartedSpace
    Langlands.Geometry.Manifold.groupDirectionalValue 𝓘(ℝ, R.zeroGroupLieAlgebra) X u
        (zeroRangeEquiv R g) =
      R.leftInvariantDerivative X (u ∘ zeroRangeEquiv R) g := by
  let := (zeroExpStructure R).chartedSpace
  let := (zeroExpStructure R).lieGroup ∞
  set h := zeroRangeEquiv R g
  have hφ : ContDiffAt ℝ ∞ (fun Y : R.zeroGroupLieAlgebra => u (h * (zeroExpStructure R).expG Y))
      0 := (zeroExpStructure R).contMDiffAt_iff_expG.mp (hu h)
  have hm : HasMFDerivAt 𝓘(ℝ, R.zeroGroupLieAlgebra) 𝓘(ℝ, ℂ) (fun y => u (h * y)) 1
      (fderiv ℝ (fun Y : R.zeroGroupLieAlgebra => u (h * (zeroExpStructure R).expG Y)) 0) := by
    refine ⟨(hu.continuous.comp (continuous_const.mul continuous_id)).continuousAt, ?_⟩
    have e1 : (extChartAt 𝓘(ℝ, R.zeroGroupLieAlgebra) (1 : zeroToUnits R |>.range)) 1 = 0 := by
      simp only [extChartAt, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
        Function.id_comp]
      exact (zeroExpStructure R).chart_self 1
    have e2 : writtenInExtChartAt 𝓘(ℝ, R.zeroGroupLieAlgebra) 𝓘(ℝ, ℂ)
        (1 : zeroToUnits R |>.range) (fun y => u (h * y)) =
        fun Y : R.zeroGroupLieAlgebra => u (h * (zeroExpStructure R).expG Y) := by
      funext Y
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        Function.comp_apply, id]
      change u (h * (1 * (zeroExpStructure R).expG Y)) = _
      rw [one_mul]
    rw [e2, e1, modelWithCornersSelf_coe, Set.range_id, hasFDerivWithinAt_univ]
    exact (hφ.differentiableAt (by simp)).hasFDerivAt
  have hval := hm.mfderiv
  unfold Langlands.Geometry.Manifold.groupDirectionalValue mvfderiv
  rw [hval]
  show (fderiv ℝ (fun Y : R.zeroGroupLieAlgebra => u (h * (zeroExpStructure R).expG Y)) 0) X = _
  have hc : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const X
  have hd := ((hφ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc
    (by simp)).deriv
  rw [← hd]
  simp only [leftInvariantDerivative, Function.comp_apply, map_mul, zeroRangeEquiv_zeroGroupExp]
  rfl

/-! ### Differentiation under the integral over `K` -/

/-- The inclusion `K → ⁰G`. -/
def maximalCompactToZero (k : R.maximalCompact) : R.zeroGroup :=
  Subgroup.inclusion R.maximalCompact_le_zeroGroup k

theorem continuous_maximalCompactToZero : Continuous R.maximalCompactToZero :=
  continuous_subtype_val.subtype_mk _

/-- A family `Ψ k` (`k ∈ K`) of functions on `⁰G` whose iterated left invariant derivatives are
smooth and jointly continuous on `K × ⁰G`. -/
def IsSmoothKFamily (Ψ : R.maximalCompact → R.zeroGroup → ℂ) : Prop :=
  ∀ w : List R.zeroGroupLieAlgebra,
    (∀ k, R.IsSmoothOnZeroGroup (w.foldr R.leftInvariantDerivative (Ψ k))) ∧
    Continuous (fun p : R.maximalCompact × R.zeroGroup =>
      w.foldr R.leftInvariantDerivative (Ψ p.1) p.2)

theorem IsSmoothKFamily.step {Ψ : R.maximalCompact → R.zeroGroup → ℂ}
    (hΨ : R.IsSmoothKFamily Ψ) (X : R.zeroGroupLieAlgebra) :
    R.IsSmoothKFamily (fun k => R.leftInvariantDerivative X (Ψ k)) := by
  intro w
  have h := hΨ (w ++ [X])
  simpa only [List.foldr_append, List.foldr_cons, List.foldr_nil] using h

/-- **Differentiation under the integral over `K`.** -/
theorem IsSmoothKFamily.integral {Ψ : R.maximalCompact → R.zeroGroup → ℂ}
    (hΨ : R.IsSmoothKFamily Ψ) :
    R.IsSmoothOnZeroGroup (fun x => ∫ k, Ψ k x ∂R.maximalCompactHaar) ∧
      ∀ X : R.zeroGroupLieAlgebra,
        R.leftInvariantDerivative X (fun x => ∫ k, Ψ k x ∂R.maximalCompactHaar) =
          fun x => ∫ k, R.leftInvariantDerivative X (Ψ k) x ∂R.maximalCompactHaar := by
  let := (zeroExpStructure R).chartedSpace
  let := (zeroExpStructure R).lieGroup ∞
  let e := zeroRangeEquiv R
  let A := {Ψ : R.maximalCompact → R.zeroGroup → ℂ // R.IsSmoothKFamily Ψ}
  let f : A → R.maximalCompact → (zeroToUnits R).range → ℂ := fun a k h => a.1 k (e.symm h)
  let step : R.zeroGroupLieAlgebra → A → A :=
    fun X a => ⟨fun k => R.leftInvariantDerivative X (a.1 k), a.2.step R X⟩
  have hs : ∀ a k, ContMDiff 𝓘(ℝ, R.zeroGroupLieAlgebra) 𝓘(ℝ, ℂ) ∞ (f a k) := fun a k =>
    contMDiff_comp_zeroRangeEquiv_symm R ((a.2 []).1 k)
  have hcomp : ∀ a k, f a k ∘ e = a.1 k := fun a k => by
    funext g; simp [f, e]
  have hder : ∀ a k X, Langlands.Geometry.Manifold.groupDirectionalValue
      𝓘(ℝ, R.zeroGroupLieAlgebra) X (f a k) = f (step X a) k := by
    intro a k X
    funext h
    have h1 := groupDirectionalValue_range R (hs a k) X (e.symm h)
    rw [ContinuousMulEquiv.apply_symm_apply] at h1
    rw [h1, hcomp]
  have hmeas : ∀ a h, AEStronglyMeasurable (fun k => f a k h) R.maximalCompactHaar :=
    fun a h => ((a.2 []).2.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hdom : ∀ a (g₀ : (zeroToUnits R).range), ∃ U ∈ 𝓝 g₀, ∃ bound : R.maximalCompact → ℝ,
      Integrable bound R.maximalCompactHaar ∧ ∀ k, ∀ g ∈ U, ‖f a k g‖ ≤ bound k := by
    intro a g₀
    have := (zeroExpStructure R).locallyCompactSpace
    obtain ⟨U, hUc, hU⟩ := exists_compact_mem_nhds g₀
    have hcont : Continuous (fun p : R.maximalCompact × (zeroToUnits R).range => f a p.1 p.2) :=
      (a.2 []).2.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
    obtain ⟨B, hB⟩ := (isCompact_univ.prod hUc).exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨U, hU, fun _ => B, integrable_const B,
      fun k g hg => hB (k, g) ⟨Set.mem_univ k, hg⟩⟩
  obtain ⟨h1, h2⟩ := Langlands.Geometry.Manifold.contMDiff_integral_of_dominated_invariantDerivatives
    step hs hder hmeas hdom
  let a : A := ⟨Ψ, hΨ⟩
  have hΦ : (fun x => ∫ k, Ψ k x ∂R.maximalCompactHaar) =
      (fun h => ∫ k, f a k h ∂R.maximalCompactHaar) ∘ e := by
    funext x; simp [f, e, a]
  refine ⟨?_, fun X => ?_⟩
  · rw [hΦ]; exact isSmoothOnZeroGroup_of_contMDiff_range R (h1 a)
  · rw [hΦ]
    funext x
    rw [← groupDirectionalValue_range R (h1 a) X x, h2 a X]
    simp [f, step, e, a]

theorem IsSmoothKFamily.rightInvariantDerivative_integral
    {Ψ : R.maximalCompact → R.zeroGroup → ℂ} (hΨ : R.IsSmoothKFamily Ψ)
    (X : R.zeroGroupLieAlgebra) :
    R.rightInvariantDerivative X (fun x => ∫ k, Ψ k x ∂R.maximalCompactHaar) =
      fun x => ∫ k, R.rightInvariantDerivative X (Ψ k) x ∂R.maximalCompactHaar := by
  funext x
  rw [rightInvariantDerivative_eq_left, (hΨ.integral R).2]
  simp only [rightInvariantDerivative_eq_left]

/-! ### Expansion of conjugated derivatives in a basis -/

theorem continuous_repr_zeroAd {ι : Type*} (b : Module.Basis ι ℝ R.zeroGroupLieAlgebra)
    (X : R.zeroGroupLieAlgebra) (i : ι) :
    Continuous (fun k : R.zeroGroup => b.repr (R.zeroAd k X) i) := by
  have hu : Continuous (fun k : R.zeroGroup => R.toUnits (k : G)) :=
    R.isEmbedding.continuous.comp continuous_subtype_val
  have h0 : Continuous (fun k : R.zeroGroup => (R.zeroAd k X : 𝔸)) := by
    simp only [coe_zeroAd]
    exact ((Units.continuous_val.comp hu).mul continuous_const).mul
      (Units.continuous_coe_inv.comp hu)
  have h1 : Continuous (fun k : R.zeroGroup => R.zeroAd k X) := h0.subtype_mk _
  have h2 : Continuous (b.coord i) := LinearMap.continuous_of_finiteDimensional _
  exact h2.comp h1

theorem exists_expansion_right (right : List R.zeroGroupLieAlgebra) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → R.zeroGroup → ℂ)
      (rs : ι → List R.zeroGroupLieAlgebra),
      (∀ i, Continuous (c i)) ∧
      ∀ F : R.zeroGroup → ℂ, R.IsSmoothOnZeroGroup F → ∀ k : R.zeroGroup,
        (right.map (R.zeroAd k)).foldr R.rightInvariantDerivative F =
          ∑ i, c i k • (rs i).foldr R.rightInvariantDerivative F := by
  let b := Module.finBasis ℝ R.zeroGroupLieAlgebra
  induction right with
  | nil =>
    exact ⟨Unit, inferInstance, fun _ _ => 1, fun _ => [], fun _ => continuous_const,
      fun F _ k => by simp⟩
  | cons X right ih =>
    obtain ⟨ι, _, c, rs, hc, hexp⟩ := ih
    refine ⟨ι × Fin (Module.finrank ℝ R.zeroGroupLieAlgebra), inferInstance,
      fun p k => c p.1 k * ((b.repr (R.zeroAd k X) p.2 : ℝ) : ℂ), fun p => b p.2 :: rs p.1,
      fun p => (hc p.1).mul (Complex.continuous_ofReal.comp (R.continuous_repr_zeroAd b X p.2)),
      ?_⟩
    intro F hF k
    rw [List.map_cons, List.foldr_cons, hexp F hF k,
      rightInvariantDerivative_sum_smul R _ _ (fun i => hF.foldr_right R (rs i)),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rightInvariantDerivative_basis R (hF.foldr_right R (rs i)) b, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]
    rfl

/-- A mixed invariant derivative along words conjugated by `k` expands, for every smooth `F`, as
`Σ_i c_i(k) • D_i F` with words `D_i` independent of `F` and `k` and continuous coefficients. -/
theorem exists_expansion (left right : List R.zeroGroupLieAlgebra) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → R.zeroGroup → ℂ)
      (ws : ι → List R.zeroGroupLieAlgebra × List R.zeroGroupLieAlgebra),
      (∀ i, Continuous (c i)) ∧
      ∀ F : R.zeroGroup → ℂ, R.IsSmoothOnZeroGroup F → ∀ k : R.zeroGroup,
        R.mixedInvariantDerivative (left.map (R.zeroAd k)) (right.map (R.zeroAd k)) F =
          ∑ i, c i k • R.mixedInvariantDerivative (ws i).1 (ws i).2 F := by
  let b := Module.finBasis ℝ R.zeroGroupLieAlgebra
  induction left with
  | nil =>
    obtain ⟨ι, _, c, rs, hc, hexp⟩ := R.exists_expansion_right right
    exact ⟨ι, inferInstance, c, fun i => ([], rs i), hc, fun F hF k => by
      simpa [mixedInvariantDerivative] using hexp F hF k⟩
  | cons X left ih =>
    obtain ⟨ι, _, c, ws, hc, hexp⟩ := ih
    refine ⟨ι × Fin (Module.finrank ℝ R.zeroGroupLieAlgebra), inferInstance,
      fun p k => c p.1 k * ((b.repr (R.zeroAd k X) p.2 : ℝ) : ℂ),
      fun p => (b p.2 :: (ws p.1).1, (ws p.1).2),
      fun p => (hc p.1).mul (Complex.continuous_ofReal.comp (R.continuous_repr_zeroAd b X p.2)),
      ?_⟩
    intro F hF k
    have hm : ∀ i, R.IsSmoothOnZeroGroup (R.mixedInvariantDerivative (ws i).1 (ws i).2 F) :=
      fun i => hF.mixedInvariantDerivative R _ _
    have e1 : R.mixedInvariantDerivative ((X :: left).map (R.zeroAd k)) (right.map (R.zeroAd k))
        F = R.leftInvariantDerivative (R.zeroAd k X)
          (R.mixedInvariantDerivative (left.map (R.zeroAd k)) (right.map (R.zeroAd k)) F) := rfl
    rw [e1, hexp F hF k, leftInvariantDerivative_sum_smul R _ _ hm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [leftInvariantDerivative_basis R (hm i) b, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]
    rfl

/-! ### The family of conjugates of a smooth function -/

theorem continuous_zeroConj :
    Continuous (fun p : R.maximalCompact × R.zeroGroup =>
      R.zeroConj (R.maximalCompactToZero p.1) p.2) :=
  (((R.continuous_maximalCompactToZero.comp continuous_fst).mul continuous_snd).mul
    ((R.continuous_maximalCompactToZero.comp continuous_fst).inv))

theorem isSmoothKFamily_mixed {f : R.zeroGroup → ℂ} (hf : R.IsSmoothOnZeroGroup f)
    (left right : List R.zeroGroupLieAlgebra) :
    R.IsSmoothKFamily (fun k => R.mixedInvariantDerivative left right
      (f ∘ R.zeroConj (R.maximalCompactToZero k))) := by
  intro w
  have hw : ∀ k, w.foldr R.leftInvariantDerivative (R.mixedInvariantDerivative left right
      (f ∘ R.zeroConj (R.maximalCompactToZero k))) =
      R.mixedInvariantDerivative (w ++ left) right (f ∘ R.zeroConj (R.maximalCompactToZero k)) := by
    intro k
    simp only [mixedInvariantDerivative, List.foldr_append]
  refine ⟨fun k => ?_, ?_⟩
  · rw [hw]
    exact (hf.comp_zeroConj R _).mixedInvariantDerivative R _ _
  · have hfun : (fun p : R.maximalCompact × R.zeroGroup => w.foldr R.leftInvariantDerivative
        (R.mixedInvariantDerivative left right (f ∘ R.zeroConj (R.maximalCompactToZero p.1))) p.2) =
        fun p => R.mixedInvariantDerivative (w ++ left) right
          (f ∘ R.zeroConj (R.maximalCompactToZero p.1)) p.2 :=
      funext fun p => by rw [hw]
    rw [hfun]
    simp only [mixedInvariantDerivative_comp_zeroConj]
    obtain ⟨ι, _, c, ws, hc, hexp⟩ := R.exists_expansion (w ++ left) right
    simp only [Function.comp_apply, hexp f hf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((hc i).comp (R.continuous_maximalCompactToZero.comp continuous_fst)).mul
      (((hf.mixedInvariantDerivative R _ _).continuous R).comp R.continuous_zeroConj)

theorem foldr_right_conjugationAverage {f : R.zeroGroup → ℂ} (hf : R.IsSmoothOnZeroGroup f)
    (right : List R.zeroGroupLieAlgebra) :
    right.foldr R.rightInvariantDerivative (R.conjugationAverage f) =
      fun x => ∫ k, right.foldr R.rightInvariantDerivative
        (f ∘ R.zeroConj (R.maximalCompactToZero k)) x ∂R.maximalCompactHaar := by
  induction right with
  | nil => rfl
  | cons X right ih =>
    rw [List.foldr_cons, ih]
    have h := (R.isSmoothKFamily_mixed hf [] right).rightInvariantDerivative_integral R X
    simpa only [mixedInvariantDerivative, List.foldr_nil, List.foldr_cons] using h

/-- Mixed invariant derivatives of the `K`-average are the averages of the derivatives of the
conjugates. -/
theorem mixedInvariantDerivative_conjugationAverage {f : R.zeroGroup → ℂ}
    (hf : R.IsSmoothOnZeroGroup f) (left right : List R.zeroGroupLieAlgebra) :
    R.mixedInvariantDerivative left right (R.conjugationAverage f) =
      fun x => ∫ k, R.mixedInvariantDerivative left right
        (f ∘ R.zeroConj (R.maximalCompactToZero k)) x ∂R.maximalCompactHaar := by
  induction left with
  | nil => exact R.foldr_right_conjugationAverage hf right
  | cons X left ih =>
    change R.leftInvariantDerivative X
      (R.mixedInvariantDerivative left right (R.conjugationAverage f)) = _
    rw [ih]
    exact ((R.isSmoothKFamily_mixed hf left right).integral R).2 X

theorem IsSmoothOnZeroGroup.conjugationAverage {f : R.zeroGroup → ℂ}
    (hf : R.IsSmoothOnZeroGroup f) : R.IsSmoothOnZeroGroup (R.conjugationAverage f) :=
  ((R.isSmoothKFamily_mixed hf [] []).integral R).1

/-! ### Invariance of `Ξ` and `σ` under conjugation by `K` -/

/-- `σ` is bi-invariant under `K`. -/
theorem cartanLength_compact_mul_compact (k₁ k₂ : R.maximalCompact) (g : G) :
    R.cartanLength ((k₁ : G) * g * (k₂ : G)) = R.cartanLength g := by
  obtain ⟨Φ, hΦ⟩ := (cartanDecomposition 𝔸 G R).1
  obtain ⟨⟨k, X⟩, rfl⟩ : ∃ p, R.cartanMap p = g :=
    ⟨Φ.symm g, by rw [← hΦ]; exact Φ.apply_symm_apply g⟩
  rw [R.cartanMap_apply]
  have h1 := R.cartanLength_mul_exp_mul (k₁ * k) k₂ X
  have h2 := R.cartanLength_mul_exp_mul k 1 X
  simp only [Subgroup.coe_mul, Subgroup.coe_one, mul_one] at h1 h2
  rw [← mul_assoc (k₁ : G), h1, h2]

theorem cartanLength_zeroConj (k : R.maximalCompact) (x : R.zeroGroup) :
    R.cartanLength ((R.zeroConj (R.maximalCompactToZero k) x : R.zeroGroup) : G) =
      R.cartanLength (x : G) := by
  have := R.cartanLength_compact_mul_compact k k⁻¹ (x : G)
  simpa [zeroConj, maximalCompactToZero] using this

theorem sphericalXi_zeroConj (d : R.IwasawaCoordinates) (k : R.maximalCompact)
    (x : R.zeroGroup) :
    sphericalXi d ((R.zeroConj (R.maximalCompactToZero k) x : R.zeroGroup) : G) =
      sphericalXi d (x : G) := by
  have h1 := sphericalXi_mul_compact d ((k : G) * (x : G)) k⁻¹
  have h2 := sphericalXi_compact_mul d k (x : G)
  simp only [Subgroup.coe_inv] at h1
  simpa [zeroConj, maximalCompactToZero, h2] using h1

/-! ### The seminorm bound -/

/-- A pointwise bound `|φ| ≤ A Ξ (1 + σ)^{-r}` bounds the weighted supremum `ν_r(φ)` by `A`. -/
theorem nu_le_of_norm_le (d : R.IwasawaCoordinates) (r : ℝ) {φ : R.zeroGroup → ℂ} {A : ℝ}
    (h : ∀ x : R.zeroGroup,
      ‖φ x‖ ≤ A * (sphericalXi d (x : G) * (1 + R.cartanLength (x : G)) ^ (-r))) :
    HarishChandraSchwartz.nu (fun g : R.zeroGroup => sphericalXi d (g : G))
      (fun g : R.zeroGroup => R.cartanLength (g : G)) r φ ≤ ENNReal.ofReal A := by
  apply iSup_le
  intro x
  rw [HarishChandraSchwartz.weight, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hΞ := sphericalXi_pos d (x : G)
  have hb : 0 < 1 + R.cartanLength (x : G) := by linarith [R.cartanLength_nonneg (x : G)]
  have hw : 0 < (sphericalXi d (x : G))⁻¹ * (1 + R.cartanLength (x : G)) ^ r :=
    mul_pos (inv_pos.2 hΞ) (Real.rpow_pos_of_pos hb r)
  have hΞ' : sphericalXi d (x : G) ≠ 0 := hΞ.ne'
  have hr' : (1 + R.cartanLength (x : G)) ^ r ≠ 0 := (Real.rpow_pos_of_pos hb r).ne'
  calc ‖φ x‖ * ((sphericalXi d (x : G))⁻¹ * (1 + R.cartanLength (x : G)) ^ r)
      ≤ A * (sphericalXi d (x : G) * (1 + R.cartanLength (x : G)) ^ (-r)) *
          ((sphericalXi d (x : G))⁻¹ * (1 + R.cartanLength (x : G)) ^ r) :=
        mul_le_mul_of_nonneg_right (h x) hw.le
    _ = A := by
        rw [Real.rpow_neg hb.le]
        field_simp

/-- **The seminorm bound.** `ν_{left, right, r}(f̄) ≤ Σ_i M_i ν_{ws i, r}(f)` for every Schwartz
function `f`, with finitely many words `ws i` and constants `M i` independent of `f`. -/
theorem exists_seminorm_bound (d : R.IwasawaCoordinates) (left right : List R.zeroGroupLieAlgebra)
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ (ι : Type) (_ : Fintype ι) (M : ι → ℝ≥0)
      (ws : ι → List R.zeroGroupLieAlgebra × List R.zeroGroupLieAlgebra),
      ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
        schwartzDerivativeSeminorm d left right r (R.conjugationAverage f) ≤
          ∑ i, (M i : ℝ≥0∞) * schwartzDerivativeSeminorm d (ws i).1 (ws i).2 r f := by
  obtain ⟨ι, _, c, ws, hc, hexp⟩ := R.exists_expansion left right
  have hM : ∀ i, ∃ M : ℝ≥0, ∀ k : R.maximalCompact, ‖c i (R.maximalCompactToZero k)‖ ≤ M := by
    intro i
    obtain ⟨M, hM⟩ := (isCompact_univ (X := R.maximalCompact)).exists_bound_of_continuousOn
      ((hc i).comp R.continuous_maximalCompactToZero).continuousOn
    exact ⟨⟨max M 0, le_max_right _ _⟩, fun k => (hM k (Set.mem_univ k)).trans (le_max_left _ _)⟩
  choose M hM using hM
  refine ⟨ι, inferInstance, M, ws, fun f hf => ?_⟩
  have hsm := hf.1
  have hfin : ∀ i, schwartzDerivativeSeminorm d (ws i).1 (ws i).2 r f ≠ ⊤ :=
    fun i => (hf.2 _ _ r hr).ne
  set A : ℝ := ∑ i, (M i : ℝ) * (schwartzDerivativeSeminorm d (ws i).1 (ws i).2 r f).toReal
    with hA
  have hk : ∀ (x : R.zeroGroup) (k : R.maximalCompact), ‖R.mixedInvariantDerivative left right
      (f ∘ R.zeroConj (R.maximalCompactToZero k)) x‖ ≤
        A * (sphericalXi d (x : G) * (1 + R.cartanLength (x : G)) ^ (-r)) := by
    intro x k
    rw [mixedInvariantDerivative_comp_zeroConj, Function.comp_apply, hexp f hsm,
      Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    rw [hA, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    refine mul_le_mul (hM i k) ?_ (norm_nonneg _) (M i).2
    have h := HarishChandraSchwartz.norm_le_of_nu
      (Ξ := fun g : R.zeroGroup => sphericalXi d (g : G))
      (σ := fun g : R.zeroGroup => R.cartanLength (g : G))
      (fun g => sphericalXi_pos d (g : G)) (fun g => R.cartanLength_nonneg (g : G)) (hfin i)
      (R.zeroConj (R.maximalCompactToZero k) x)
    simp only [sphericalXi_zeroConj, cartanLength_zeroConj] at h
    exact h
  have hpt : ∀ x : R.zeroGroup,
      ‖R.mixedInvariantDerivative left right (R.conjugationAverage f) x‖ ≤
        A * (sphericalXi d (x : G) * (1 + R.cartanLength (x : G)) ^ (-r)) := by
    intro x
    rw [R.mixedInvariantDerivative_conjugationAverage hsm left right]
    calc _ ≤ (A * (sphericalXi d (x : G) * (1 + R.cartanLength (x : G)) ^ (-r))) *
          R.maximalCompactHaar.real Set.univ :=
          norm_integral_le_of_norm_le_const (Eventually.of_forall (hk x))
      _ = _ := by simp
  calc schwartzDerivativeSeminorm d left right r (R.conjugationAverage f)
      ≤ ENNReal.ofReal A := R.nu_le_of_norm_le d r hpt
    _ = ∑ i, (M i : ℝ≥0∞) * schwartzDerivativeSeminorm d (ws i).1 (ws i).2 r f := by
        rw [hA, ENNReal.ofReal_sum_of_nonneg
          (f := fun i => (M i : ℝ) * (schwartzDerivativeSeminorm d (ws i).1 (ws i).2 r f).toReal)
          (fun i _ => mul_nonneg (M i).2 ENNReal.toReal_nonneg)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg (M i)), ENNReal.ofReal_toReal (hfin i), ENNReal.ofReal_coe_nnreal]

end Langlands.RealReductive.RealReductiveGroup

namespace Langlands.RealReductive

open RealReductiveGroup

universe u v

/-- **The `K`-conjugation average is continuous on the Schwartz space** (Wallach 1988, 7.4.4 (1),
printed p. 245): `R.conjugationAverage` preserves `R.schwartzSpace d`, and each Schwartz seminorm
of `f̄` is bounded by a constant times a finite sum of Schwartz seminorms of `f`. -/
theorem conjugationAverageSchwartz : ConjugationAverageSchwartzStatement.{u, v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R d
  refine ⟨fun f hf => ?_, fun left right r hr => ?_⟩
  · refine ⟨hf.1.conjugationAverage R, fun left right r hr => ?_⟩
    obtain ⟨ι, _, M, ws, hb⟩ := R.exists_seminorm_bound d left right r hr
    refine (hb f hf).trans_lt ?_
    exact ENNReal.sum_lt_top.2 fun i _ =>
      ENNReal.mul_lt_top ENNReal.coe_lt_top (hf.2 _ _ r hr)
  · obtain ⟨ι, _, M, ws, hb⟩ := R.exists_seminorm_bound d left right r hr
    let e := Fintype.equivFin ι
    refine ⟨∑ i, M i, Fintype.card ι, fun j => (ws (e.symm j)).1, fun j => (ws (e.symm j)).2,
      fun _ => r, fun f hf => (hb f hf).trans ?_⟩
    rw [Equiv.sum_comp e.symm (fun i => schwartzDerivativeSeminorm d (ws i).1 (ws i).2 r f),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    gcongr
    exact Finset.single_le_sum (f := M) (fun j _ => by positivity) (Finset.mem_univ i)

end Langlands.RealReductive
