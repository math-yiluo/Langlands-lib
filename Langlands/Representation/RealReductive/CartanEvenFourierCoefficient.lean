import Langlands.Representation.RealReductive.CartanCoefficientSum
import Langlands.Representation.RealReductive.CartanRegularFactors
import Langlands.Representation.RealReductive.RhoCoverProduct
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Mathlib.MeasureTheory.Group.Integral

/-! # Vanishing of the even Fourier coefficients -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Filter Set MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open scoped _root_.Topology

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}

/-- Around any point of the ρ-cover, a local section is continuous at the base point. -/
theorem exists_rhoCoverLift_continuousAt (x : R.rhoCover 𝔥 Φ) :
    ∃ (s : R.cartanSubgroup 𝔥 → R.rhoCover 𝔥 Φ),
      (∀ h, (s h).val.1 = h) ∧ s x.val.1 = x ∧ ContinuousAt s x.val.1 := by
  let ψ := R.rhoSquareCharacter 𝔥 Φ
  let z (h : R.cartanSubgroup 𝔥) : ℂˣ :=
    Units.mk0 (Complex.exp (Complex.log (ψ (x.val.1⁻¹ * h) : ℂ) / 2)) (Complex.exp_ne_zero _)
  have hz0 : z x.val.1 = 1 := Units.ext (by simp [z])
  have hzsq (h : R.cartanSubgroup 𝔥) : z h ^ 2 = ψ (x.val.1⁻¹ * h) := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, pow_two]
    change Complex.exp (Complex.log (ψ (x.val.1⁻¹ * h) : ℂ) / 2) *
      Complex.exp (Complex.log (ψ (x.val.1⁻¹ * h) : ℂ) / 2) = _
    rw [← Complex.exp_add, add_halves, Complex.exp_log (Units.ne_zero _)]
  let s (h : R.cartanSubgroup 𝔥) : R.rhoCover 𝔥 Φ :=
    ⟨(h, x.val.2 * z h), (R.mem_rhoCover 𝔥).mpr (by
      change (x.val.2 * z h) ^ 2 = ψ h
      rw [mul_pow, hzsq, show x.val.2 ^ 2 = ψ x.val.1 from x.2, ← map_mul]
      simp)⟩
  refine ⟨s, fun _ => rfl, Subtype.ext (Prod.ext rfl (by simp [s, hz0])), ?_⟩
  let a (h : R.cartanSubgroup 𝔥) : ℂ := ψ (x.val.1⁻¹ * h)
  have ha : Continuous a :=
    Units.continuous_val.comp ((continuous_rhoSquareCharacter Φ).comp
      (continuous_const.mul continuous_id))
  have hz : ContinuousAt z x.val.1 := by
    apply Units.isEmbedding_val₀.isInducing.continuousAt_iff.mpr
    have hslit : a x.val.1 ∈ Complex.slitPlane := by simp [a]
    have hlog := (continuousAt_clog hslit).comp (f := a) ha.continuousAt
    exact Complex.continuous_exp.continuousAt.comp (hlog.div_const 2)
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  exact continuousAt_id.prodMk (continuousAt_const.mul hz)

/-- The central element `(1, -1)` exchanges the two lifts of every Cartan element. -/
def rhoCoverDeck : R.rhoCover 𝔥 Φ :=
  ⟨(1, -1), (R.mem_rhoCover 𝔥).mpr (by simp)⟩

theorem rhoCoverDeck_mul (x : R.rhoCover 𝔥 Φ) :
    (rhoCoverDeck * x).val = (x.val.1, -x.val.2) := by
  change (1 * x.val.1, (-1 : ℂˣ) * x.val.2) = _
  simp

/-- A continuous extension of the invariant integral is odd under the deck transformation. -/
theorem invariantIntegralExtension_deck_odd (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))) (f : R.zeroGroup → ℂ)
    (F : R.rhoCover 𝔥 Φ → ℂ) (hF : Continuous F)
    (hExtend : ∀ x ∈ R.rhoCoverRegularSet 𝔥 Φ, F x = R.invariantIntegral 𝔥 Φ ν f x) :
    ∀ x, F (rhoCoverDeck * x) = -F x := by
  have hdense := dense_rhoCoverRegularSet hR h𝔥 hΦ
  have hclosed : IsClosed {x | F (rhoCoverDeck * x) = -F x} :=
    isClosed_eq (hF.comp (continuous_const.mul continuous_id)) hF.neg
  have hreg : R.rhoCoverRegularSet 𝔥 Φ ⊆ {x | F (rhoCoverDeck * x) = -F x} := by
    intro x hx
    have hy : rhoCoverDeck * x ∈ R.rhoCoverRegularSet 𝔥 Φ := by
      intro α hα
      simpa only [rhoCoverDeck_mul] using hx α hα
    change F (rhoCoverDeck * x) = -F x
    rw [hExtend _ hy, hExtend _ hx]
    have hd : rhoCoverDeck * x = ⟨(x.val.1, -x.val.2), R.neg_mem_rhoCover 𝔥 x.2⟩ :=
      Subtype.ext (rhoCoverDeck_mul x)
    rw [hd, R.invariantIntegral_neg]
  intro x
  exact closure_minimal hreg hclosed (hdense x)

/-- The Fourier coefficient of an invariant integral extension at an even character vanishes. -/
theorem invariantIntegralExtension_even_coefficient_eq_zero (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))) (f : R.zeroGroup → ℂ)
    (F : R.rhoCover 𝔥 Φ → ℂ) (hF : Continuous F)
    (hExtend : ∀ x ∈ R.rhoCoverRegularSet 𝔥 Φ, F x = R.invariantIntegral 𝔥 Φ ν f x)
    (η : R.rhoCover 𝔥 Φ →* ℂˣ) (hη : Continuous η)
    (hEven : ¬ R.IsGenuineRhoCoverCharacter 𝔥 Φ η) :
    letI : MeasurableSpace (R.rhoCover 𝔥 Φ) := borel _
    letI : BorelSpace (R.rhoCover 𝔥 Φ) := ⟨rfl⟩
    ∀ (μCover : Measure (R.rhoCover 𝔥 Φ)) [μCover.IsHaarMeasure],
      (∫ x, F x * (↑((η x)⁻¹) : ℂ) ∂μCover) = 0 := by
  let : MeasurableSpace (R.rhoCover 𝔥 Φ) := borel _
  let : BorelSpace (R.rhoCover 𝔥 Φ) := ⟨rfl⟩
  intro μCover _
  let : SecondCountableTopology R.zeroGroup := R.secondCountableTopology_zeroGroup
  let : SecondCountableTopology ℂˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : SecondCountableTopology (R.cartanSubgroup 𝔥) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology (R.rhoCover 𝔥 Φ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have hSq : (rhoCoverDeck : R.rhoCover 𝔥 Φ) ^ 2 = 1 := by
    apply Subtype.ext
    simp [pow_two, rhoCoverDeck]
  have hηSq : η rhoCoverDeck ^ 2 = (1 : ℂˣ) ^ 2 := by rw [← map_pow, hSq, map_one, one_pow]
  have hDeck : η rhoCoverDeck = 1 := by
    rcases Units.sq_eq_sq_iff_eq_or_eq_neg.mp hηSq with h | h
    · exact h
    · exfalso
      refine hEven ⟨hη, fun x y h₁ h₂ => ?_⟩
      have hy : y = rhoCoverDeck * x :=
        Subtype.ext ((show y.val = (x.val.1, -x.val.2) from
          Prod.ext h₁ h₂).trans (rhoCoverDeck_mul x).symm)
      rw [hy, map_mul, h, neg_one_mul]
  let integrand (x : R.rhoCover 𝔥 Φ) := F x * (↑((η x)⁻¹) : ℂ)
  have hOdd (x : R.rhoCover 𝔥 Φ) : integrand (rhoCoverDeck * x) = -integrand x := by
    dsimp only [integrand]
    rw [invariantIntegralExtension_deck_odd hR h𝔥 hΦ ν f F hF hExtend,
      map_mul, hDeck, one_mul, neg_mul]
  have hi := integral_mul_left_eq_self (μ := μCover) integrand rhoCoverDeck
  simp_rw [hOdd, integral_neg] at hi
  change (∫ x, integrand x ∂μCover) = 0
  exact (neg_eq_self.mp hi)

end Langlands.RealReductive.RealReductiveGroup
