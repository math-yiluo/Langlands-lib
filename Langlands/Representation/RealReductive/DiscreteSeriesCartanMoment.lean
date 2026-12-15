import Langlands.Representation.RealReductive.DiscreteSeriesCartanMomentRecognition
import Langlands.Representation.RealReductive.DiscreteEllipticOrthogonalityProof

/-! # Proportionality on the regular compact Cartan -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {lam : 𝔱 →ₗ[ℝ] ℂ} {Θ Ψ : R.zeroGroup → ℂ}

/-- Restriction to the regular locus of the compact Cartan in a full slice. -/
def regularCompactCartanRestriction (R : RealReductiveGroup A G) (h : R.zeroGroup = ⊤)
    (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (Θ : R.zeroGroup → ℂ) :
    {t : R.compactCartanSubgroup 𝔱 // R.IsRegular (t : G)} → ℂ :=
  fun t => Θ ((R.fullSliceEquiv h).symm (t.val : G))

theorem IsDiscreteSeriesCharacterFormula.regularCompactCartanRestriction_eq
    (hΘ : R.IsDiscreteSeriesCharacterFormula 𝔱 lam Θ)
    (hΨ : R.IsDiscreteSeriesCharacterFormula 𝔱 lam Ψ) (ht : R.IsCompactCartan 𝔱)
    (h : R.zeroGroup = ⊤) :
    R.regularCompactCartanRestriction h 𝔱 Θ = R.regularCompactCartanRestriction h 𝔱 Ψ := by
  funext t
  exact R.eq_on_compactCartan_of_same_characterFormula ht hΘ hΨ
    ((R.fullSliceEquiv h).symm (t.val : G)) t.val.property t.property

/-- Proportionality on the regular locus passes to each compact Cartan moment. -/
theorem cartanMoment_of_regularCompactCartanRestriction_smul (h : R.zeroGroup = ⊤)
    [MeasurableSpace R.zeroGroup] [MeasurableSpace (R.compactCartanSubgroup 𝔱)]
    [BorelSpace (R.compactCartanSubgroup 𝔱)] (μ : Measure R.zeroGroup)
    (τ : Measure (R.compactCartanSubgroup 𝔱)) (f : G → ℂ) {c : ℂ}
    (he : R.regularCompactCartanRestriction h 𝔱 Θ = c • R.regularCompactCartanRestriction h 𝔱 Ψ) :
    R.cartanMoment h 𝔱 μ τ f Θ = c * R.cartanMoment h 𝔱 μ τ f Ψ := by
  unfold cartanMoment
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (R.isOpen_regularSet.preimage continuous_subtype_val).measurableSet
  intro t ht
  have he' : Θ ((R.fullSliceEquiv h).symm (t : G)) = c * Ψ ((R.fullSliceEquiv h).symm (t : G)) :=
    congrFun he ⟨t, ht⟩
  dsimp only
  rw [he', mul_left_comm _ c, mul_assoc c]

/-- The restriction of a discrete series character to a compact Cartan identifies
its representation even if the normalization of the restriction is unknown. -/
theorem isEquivalent_of_regularCompactCartanRestriction_smul
    (hG : ConnectedSpace G) (h : R.zeroGroup = ⊤) (ht : R.IsCompactCartan 𝔱)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} (hμ : μ.IsHaarMeasure)
    {π σ : HilbertRepresentation.{v,w} G}
    (hi : π.IsIrreducible) (hd : IsDiscreteSeries R π μ)
    (hi' : σ.IsIrreducible) (hd' : IsDiscreteSeries R σ μ)
    (hΘ : IsRegularCharacterFunction (R := R) π 1 μ Θ)
    (hΨ : IsRegularCharacterFunction (R := R) σ 1 μ Ψ) {c : ℂ}
    (he : R.regularCompactCartanRestriction h 𝔱 Θ = c • R.regularCompactCartanRestriction h 𝔱 Ψ) :
    c ≠ 0 ∧ π.IsEquivalent σ := by
  let B := R.compactCartanSubgroup 𝔱
  let : T2Space G := R.t2Space
  let : CompactSpace B := R.compactSpace_compactCartanSubgroup ht
  let : MeasurableSpace B := borel B
  let : BorelSpace B := ⟨rfl⟩
  let τ : Measure B := Measure.haarMeasure ⊤
  have hτ : τ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  have hp : IsProbabilityMeasure τ := ⟨Measure.haarMeasure_self⟩
  obtain ⟨x, hx, hx0⟩ := R.exists_nonzero_kFiniteVector hi
  have ho := discreteEllipticOrthogonality.{u,v,w} R hG h 𝔱 ht μ hμ τ hτ hp π
  have hrefl : π.IsEquivalent π := ⟨ContinuousLinearEquiv.refl ℂ _, fun _ _ => rfl⟩
  have hm := (ho π hi hd hi hd x hx hx0 Θ hΘ).mpr hrefl
  rw [cartanMoment_of_regularCompactCartanRestriction_smul h μ τ _ he] at hm
  exact ⟨left_ne_zero_of_mul hm, (ho σ hi hd hi' hd' x hx hx0 Ψ hΨ).mp (right_ne_zero_of_mul hm)⟩

end Langlands.RealReductive.RealReductiveGroup
