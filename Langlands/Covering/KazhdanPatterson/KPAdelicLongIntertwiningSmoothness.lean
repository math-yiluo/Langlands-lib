import Langlands.Covering.GenuineArchimedeanIntegral
import Langlands.Covering.KazhdanPatterson.KPEisensteinDerivativeSeriesBounds
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatCenterCharacter
import Langlands.Covering.KazhdanPatterson.KPIntertwiningFiniteLevel
import Langlands.Covering.KazhdanPatterson.KPStarSectionExchange

/-! # Archimedean smoothness of the adelic long intertwining integral -/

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
  {A : Type v} [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- In the global convergence chamber, the long integral of a flat inducing
section is archimedean smooth, as is its height normalization. -/
theorem isArchimedeanSmooth_kpNormalizedLongIntertwining
    (hμ : IsCovolumeOneAdeleHaar μ)
    {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    (ν : Fin r → ℂ) (hν : IsKPEisensteinDominant (fun i => l i + (ν i).re)) :
    letI := D.adelicTopology
    IsArchimedeanSmooth (kpNumberFieldAdelicProjection D)
      (kpNormalizedIntertwining D hOpen hπ hA σ hσ μ Fin.revPerm
        (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) ν) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have : BorelSpace (Adeles K) := ⟨rfl⟩
  have := adeles_secondCountableTopology K
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let a (Y : permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹ → Adeles K) :=
    (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹ *
      borelUnipotentLift U (weylInversionMatrix Fin.revPerm Y)
  let G := flatBorelFamily p f ν
  let s (i : Fin r) := l i + (ν i).re + borelRho r i
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  have hG := flatBorelFamily_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf ν
  have hsec (X : ArchimedeanGL.EnvelopingAlgebra K r) :=
    kpEisensteinSections_envelopingDerivative D σ c hOpen hπ hA hσ X hG
  have ha : Continuous a :=
    continuous_const.mul (continuous_borelUnipotentLift_weylInversionMatrix U Fin.revPerm)
  have hint : Integrable (fun Y => iwasawaWeight K r s (p (a Y))) (Measure.pi fun _ => μ) :=
    integrable_iwasawaWeight_weylInversion D hOpen hπ hA σ hσ μ hμ hν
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

end Langlands.KazhdanPatterson
