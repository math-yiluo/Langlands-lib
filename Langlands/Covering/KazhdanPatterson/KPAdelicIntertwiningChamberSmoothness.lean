import Langlands.Covering.GenuineArchimedeanIntegral
import Langlands.Covering.KazhdanPatterson.KPEisensteinDerivativeSeriesBounds
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatCenterCharacter
import Langlands.Covering.KazhdanPatterson.KPIntertwiningFiniteLevel
import Langlands.Covering.KazhdanPatterson.KPIntertwiningInversionHolomorphy

/-! # Archimedean smoothness of the adelic Borel intertwining integrals -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight NumberField
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- On the inversion-root convergence set the normalized intertwining integral
of a flat inducing section is archimedean smooth. -/
theorem isArchimedeanSmooth_kpNormalizedIntertwining_of_inversions
    (hμ : IsCovolumeOneAdeleHaar μ)
    {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    (w : Equiv.Perm (Fin r)) (ν : Fin r → ℂ)
    (hν : ν ∈ kpIntertwiningInversionConvergenceSet w l) :
    letI := D.adelicTopology
    IsArchimedeanSmooth (kpNumberFieldAdelicProjection D)
      (kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w
        (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) ν) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have : BorelSpace (Adeles K) := ⟨rfl⟩
  have := adeles_secondCountableTopology K
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let a (Y : permutationInversions r w⁻¹ → Adeles K) :=
    (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
      borelUnipotentLift U (weylInversionMatrix w Y)
  let G := flatBorelFamily p f ν
  let s (i : Fin r) := l i + (ν i).re + borelRho r i
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  have hG := flatBorelFamily_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf ν
  have hsec (X : ArchimedeanGL.EnvelopingAlgebra K r) :=
    kpEisensteinSections_envelopingDerivative D σ c hOpen hπ hA hσ X hG
  have ha : Continuous a :=
    continuous_const.mul (continuous_borelUnipotentLift_weylInversionMatrix U w)
  have hint : Integrable (fun Y => iwasawaWeight K r s (p (a Y))) (Measure.pi fun _ => μ) :=
    by
      let weight (e : D.cocycle.Extension) : ℂ := iwasawaWeight K r s (p e)
      have hw : Continuous weight := Complex.continuous_ofReal.comp
        ((continuous_iwasawaWeight K r s).comp hp.continuous)
      have hb (e : D.cocycle.Extension) : ‖weight e‖ ≤ 1 * iwasawaWeight K r s (p e) := by
        simp only [weight, Complex.norm_real, Real.norm_eq_abs, one_mul]
        exact le_of_eq (abs_of_nonneg (iwasawaWeight_pos K r s (p e)).le)
      have hi := integrable_borelIntertwiningIntegrand_of_sphericalBound_of_inversions U hμ
        (w := w) (l := fun i => l i + (ν i).re) hν hw hb (1 : D.cocycle.Extension)
      simpa only [borelIntertwiningIntegrand, weight, a, mul_one, Function.comp_def,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (iwasawaWeight_pos K r s _).le] using hi.norm
  apply IsArchimedeanSmooth.flatBorelFamily
  refine archimedeanSmooth_integral_of_dominated_envelopingDerivatives a hp
    (φ := G) hG.1.2.1 ?_ ?_
  · intro X g
    exact ((hsec X).1.1.comp (ha.mul continuous_const)).aestronglyMeasurable
  · intro X C hC
    obtain ⟨M, hM, hMbound⟩ := kpEisensteinSection_exists_norm_le_iwasawaWeight
      D hA hOpen hπ c σ hσ (IsKPEisensteinCharacter.twist D c hOpen hπ hσ hω ν)
      (hl.twist D c ν) (hsec X)
    obtain ⟨B, _, hBbound⟩ := exists_iwasawaWeight_mul_le_of_isCompact K r s
      (hC.image hp.continuous)
    refine ⟨fun Y => (M * B) * iwasawaWeight K r s (p (a Y)), hint.const_mul _, ?_⟩
    intro Y g hg
    calc
      ‖envelopingDerivative p X G (a Y * g)‖ ≤ M * iwasawaWeight K r s (p (a Y) * p g) := by
        rw [← map_mul]
        exact hMbound _
      _ ≤ M * (B * iwasawaWeight K r s (p (a Y))) :=
        mul_le_mul_of_nonneg_left (hBbound (p (a Y)) (p g) ⟨g, hg, rfl⟩) hM.le
      _ = (M * B) * iwasawaWeight K r s (p (a Y)) := (mul_assoc _ _ _).symm

/-- On the inversion-root convergence set the normalized integral of a flat
section belongs to the space for the conjugate inducing character. -/
def KPAdelicIntertwiningChamberSmoothnessStatement : Prop :=
  ∀ [Finite A], IsCovolumeOneAdeleHaar μ →
  ∀ {ε : A →* ℂˣ} {ω ω' : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ},
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ w : Equiv.Perm (Fin r),
      IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w)) ω ω' →
      ∀ {f : D.cocycle.Extension → ℂ}, f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω →
        ∀ ν ∈ kpIntertwiningInversionConvergenceSet w l,
          kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w
              (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) ν ∈
            kpEisensteinSections D c σ hOpen hπ hA hσ ω'

theorem kpNormalizedIntertwining_mem_kpEisensteinSections_of_inversions :
    KPAdelicIntertwiningChamberSmoothnessStatement D c hOpen hπ hA σ hσ μ := by
  intro _ hμ ε ω ω' l hω hl w hω' f hf ν hν
  exact kpNormalizedIntertwining_mem_kpEisensteinSections_of_isArchimedeanSmooth D c hOpen hπ hA σ hσ
    μ hμ w hω' hf (isFlatBorelFamily_flatBorelFamily _ f) ν
    (isArchimedeanSmooth_kpNormalizedIntertwining_of_inversions D c hOpen hπ hA σ hσ μ
      hμ hω hl hf w ν hν)

end Langlands.KazhdanPatterson
