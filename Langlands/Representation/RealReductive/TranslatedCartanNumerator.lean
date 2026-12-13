import Langlands.Algebra.HarishChandra.WeylWallRoundTrip
import Langlands.Representation.RealReductive.RegularCartanNumeratorProjection
import Langlands.Representation.RealReductive.LocalTraceTranslation
import Langlands.Representation.RealReductive.FullSliceCharacterConjugation

/-! # Support of a Weyl numerator after translation onto a wall -/
noncomputable section

open MeasureTheory Filter Set Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.Analysis Langlands.Analysis.SmoothCartesianGerm
open scoped BigOperators Classical ContDiff Manifold TensorProduct Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i j

private theorem sum_uniqueWallShift {E K : Type*} [AddCommGroup E] [Module ℂ E]
    (W : Subgroup (E ≃ₗ[ℂ] E)) [Fintype W] [Fintype K] (Λ₀ Λ₁ : E) (μ : K → E)
    (hs : IsUniqueWallShift W Λ₀ Λ₁ μ) (κ : W → ℂ) (a : K → ℂ) :
    ∃ c : W → ℂ, (∀ w, c w ≠ 0 → κ w ≠ 0) ∧ ∀ f : E → ℂ,
      (∑ p : W × K, (if ∃ t : W, t.val (p.1.val.symm Λ₁ + μ p.2) = Λ₀ then
        κ p.1 * a p.2 else 0) * f (p.1.val.symm Λ₁ + μ p.2)) =
      ∑ w : W, c w * f (w.val.symm Λ₀) := by
  let q (w : W) (i : K) := if ∃ t : W, t.val (w.val.symm Λ₁ + μ i) = Λ₀ then κ w * a i else 0
  refine ⟨fun w => ∑ i, q w i, ?_, ?_⟩
  · intro w hw hκ
    exact hw (Finset.sum_eq_zero fun i _ => by simp [q, hκ])
  intro f
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change q w i * f (w.val.symm Λ₁ + μ i) = _
  by_cases he : ∃ t : W, t.val (w.val.symm Λ₁ + μ i) = Λ₀
  · obtain ⟨k, hk, hu⟩ := hs w⁻¹
    have heq : w.val.symm Λ₁ + μ i = w.val.symm Λ₀ := by
      rw [hu i he]; exact hk
    rw [heq]
  · simp only [q, ite_eq_right he, zero_mul]

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "W" => rootReflectionGroup H

variable {F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]
  {K : Type j} [Fintype K]

set_option maxHeartbeats 1300000 in
/-- Translation with unique downward shifts preserves the indexing of the seed
numerator by the Weyl group. Each nonzero output coefficient comes from a
nonzero coefficient at the corresponding index of the seed. -/
theorem exists_cartanSliceNumerator_of_uniqueWallShift
    (h₀ : R.zeroGroup = ⊤) (h𝔱 : R.IsCartanSubalgebra 𝔱) {X₀ : H}
    (hX : IsRealRegular H X₀) (B : SortedWeightBasis H X₀) (C : WeightBasis H)
    {g : G} (hg : R.IsRegular g) (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y)
    {θ : R.zeroGroup → ℂ} {Θ : G → ℂ} {z : R.envelopingCenter}
    (hderiv : IsLocalTensorCharacterDerivative F θ z Θ)
    (hclass : IsConjugationInvariantNear (θ ∘ (R.fullSliceEquiv h₀).symm) g)
    [Fintype W] (Λ₀ Λ₁ : H →ₗ[ℂ] ℂ) (κ : W → ℂ)
    (hexp : R.HasCartanSliceNumerator B (C.rho X₀) g (θ ∘ (R.fullSliceEquiv h₀).symm)
      (fun w : W => w.val.symm Λ₁) κ)
    (b : Module.Basis K ℂ F.Space) (wt : K → 𝔱 →ₗ[ℝ] ℂ)
    (hwt : ∀ (y : 𝔱) i, F.action (R.cartanSlice 𝔱 y) (b i) = Complex.exp (wt i y) • b i)
    (hshift : IsUniqueWallShift W Λ₀ Λ₁ (fun i => R.cartanSliceForm 𝔱 (wt i)))
    (hz : R.cartanSliceParameterCharacter h𝔱 Λ₀ z = 1)
    (hselect : ∀ (w : W) i,
      R.cartanSliceParameterCharacter h𝔱 (w.val.symm Λ₁ + R.cartanSliceForm 𝔱 (wt i)) ≠
        R.cartanSliceParameterCharacter h𝔱 Λ₀ →
      R.cartanSliceParameterCharacter h𝔱 (w.val.symm Λ₁ + R.cartanSliceForm 𝔱 (wt i)) z = 0) :
    ∃ c : W → ℂ, R.HasCartanSliceNumerator B (C.rho X₀) g Θ
      (fun w : W => w.val.symm Λ₀) c ∧ ∀ w, c w ≠ 0 → κ w ≠ 0 := by
  have h := R.cartanSliceNumerator_of_isLocalTensorCharacterDerivative h₀ h𝔱 hX B C hg hfix
    hderiv hclass _ κ hexp b wt hwt Λ₀ hz hselect
  obtain ⟨c, hc, heq⟩ := sum_uniqueWallShift W Λ₀ Λ₁ (fun i => R.cartanSliceForm 𝔱 (wt i))
    hshift κ (fun i => b.coord i (F.action g (b i)))
  refine ⟨c, ?_, hc⟩
  unfold HasCartanSliceNumerator at h ⊢
  filter_upwards [h] with x hx
  refine hx.trans (Eq.trans ?_ (heq fun Λ => Complex.exp (R.cartanSliceRestrictForm 𝔱 Λ x)))
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold projectedCartanCoefficient
  congr 2

/-- The tensor factor has an eigenbasis on this slice whose weights
translate the seed parameter to the target uniquely at every Weyl index. -/
def HasCartanWallShiftBasis (F : HilbertRepresentation.{v, w} G) (Λ₀ Λ₁ : H →ₗ[ℂ] ℂ) : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ F.Space) (wt : Fin n → 𝔱 →ₗ[ℝ] ℂ),
    (∀ (y : 𝔱) i, F.action (R.cartanSlice 𝔱 y) (b i) = Complex.exp (wt i y) • b i) ∧
    IsUniqueWallShift W Λ₀ Λ₁ (fun i => R.cartanSliceForm 𝔱 (wt i))

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {ν : Measure R.zeroGroup} [ν.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ}
  {δ π : HilbertRepresentation.{v, w} G}

set_option maxHeartbeats 1500000 in
/-- Use a projector separating the finitely many shifted parameters. Uniqueness
on the regular set gives the numerator for the specified trace density. -/
theorem exists_nonpos_cartanSliceNumerator_of_wallShiftBasis
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (h𝔱 : R.IsCartanSubalgebra 𝔱) {X₀ : H}
    (hX : IsRealRegular H X₀) (B : SortedWeightBasis H X₀) (C : WeightBasis H)
    {g : G} (hg : R.IsRegular g) (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y)
    {θ : R.zeroGroup → ℂ} {Θ : G → ℂ} (hθ : IsRegularCharacterFunction π χ ν θ)
    (hΘ : IsLocalRegularTraceDensity δ χ ν Θ)
    [Fintype W] (Λ₀ Λ₁ : H →ₗ[ℂ] ℂ) (κ : W → ℂ)
    (hexp : R.HasCartanSliceNumerator B (C.rho X₀) g (θ ∘ (R.fullSliceEquiv h₀).symm)
      (fun w : W => w.val.symm Λ₁) κ)
    (hshift : R.HasCartanWallShiftBasis F Λ₀ Λ₁)
    (hproject : ∀ {J : Type u} [Finite J] (ψ : J → R.envelopingCenter →ₐ[ℂ] ℂ),
      ∃ (z : R.envelopingCenter) (Φ : G → ℂ),
        R.cartanSliceParameterCharacter h𝔱 Λ₀ z = 1 ∧
        (∀ j, ψ j ≠ R.cartanSliceParameterCharacter h𝔱 Λ₀ → ψ j z = 0) ∧
        IsLocalRegularTraceDensity δ χ ν Φ ∧ IsLocalTensorCharacterDerivative F θ z Φ)
    (d : 𝔱) (hsign : ∀ w : W, κ w ≠ 0 →
      (R.cartanSliceRestrictForm 𝔱 (w.val.symm Λ₀) d).re ≤ 0) :
    ∃ c : W → ℂ, R.HasCartanSliceNumerator B (C.rho X₀) g Θ
      (fun w : W => w.val.symm Λ₀) c ∧ ∀ w : W, c w ≠ 0 →
        (R.cartanSliceRestrictForm 𝔱 (w.val.symm Λ₀) d).re ≤ 0 := by
  obtain ⟨n, b, wt, hwt, hu⟩ := hshift
  obtain ⟨z, Φ, hz, hsel, hΦ, hder⟩ := hproject (fun p : W × Fin n =>
    R.cartanSliceParameterCharacter h𝔱 (p.1.val.symm Λ₁ + R.cartanSliceForm 𝔱 (wt p.2)))
  have hder' : IsLocalTensorCharacterDerivative F θ z Θ := by
    have he := eqOn_regularSet_of_isLocalRegularTraceDensity h₀ hs hΘ hΦ
    intro x hx
    obtain ⟨U, hxU, hU, q, hq, heq⟩ := hder x hx
    exact ⟨U, hxU, hU, q, hq, (he.mono hU).trans heq⟩
  have hclass : IsConjugationInvariantNear (θ ∘ (R.fullSliceEquiv h₀).symm) g :=
    ⟨R.regularSet, R.isOpen_regularSet, hg, fun x y hx _ =>
      R.fullSliceCharacter_mul_mul_inv h₀ hs hθ y x hx⟩
  obtain ⟨c, hc, hsub⟩ := R.exists_cartanSliceNumerator_of_uniqueWallShift h₀ h𝔱 hX B C hg hfix
    hder' hclass Λ₀ Λ₁ κ hexp b wt hwt hu hz (fun w i => hsel (w, i))
  exact ⟨c, hc, fun w hw => hsign w (hsub w hw)⟩

end Langlands.RealReductive.RealReductiveGroup
