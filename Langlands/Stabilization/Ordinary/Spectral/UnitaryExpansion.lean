import Langlands.TraceFormula.Ordinary.InductionSystem

/-! The unitary contribution at one radius and its two adjacent differences. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

open MeasureTheory
open scoped Classical
open Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral

open LeviSystem LeviInputs.Level

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar

universe w u v
variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}

/-- The inducing families have the specified discrete labels and outside
factors. The operator comparison is required at every Levi and test. -/
structure UnitaryExpansion (L : B.Level) [∀ M, MeasurableSpace (L.Rep.{0} M)]
    (Q : B.Spectra.{u}) (t : ℝ) where
  families : L.InducingFamilies.{0}
  labels : GlobalLabels.{w} families t
  outside : OutsideData labels
  ops : L.CharacterData.{0,v}
  compare : ∀ N (f : L.Tests N), RadiusComparison outside ops Q f

namespace UnitaryExpansion

variable {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)]
  {Q : B.Spectra.{u}} {t : ℝ} (E : UnitaryExpansion.{w,u,v} L Q t)

theorem integrable (f : L.Tests S.ambient) :
    Integrable (fun π => spectralCoefficient E.outside S.ambient π *
      E.ops.ordinary S.ambient π f) (E.families.spectralMeasure S.ambient) := by
  simpa only [SpectralOperators.weighted_self] using
    (E.compare S.ambient f).comparison.integrable S.ambient le_rfl

/-- The term with the full coefficient and the ordinary trace in (3.16). -/
def unitary : L.Tests S.ambient →ₗ[ℂ] ℂ where
  toFun := unitaryContribution E.ops E.families.spectralMeasure (spectralCoefficient E.outside)
  map_add' f g := by
    simp only [unitaryContribution, map_add, mul_add]
    exact integral_add (E.integrable f) (E.integrable g)
  map_smul' c f := by
    simp only [unitaryContribution, map_smul, smul_eq_mul, RingHom.id_apply]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun _ => mul_left_comm _ _ _

theorem unitary_apply (f : L.Tests S.ambient) :
    E.unitary f = ∫ π, spectralCoefficient E.outside S.ambient π *
      E.ops.ordinary S.ambient π f ∂E.families.spectralMeasure S.ambient := rfl

/-- The proper invariant weighted character terms of (3.13). -/
def weighted (f : L.Tests S.ambient) : ℂ :=
  ∑ M ∈ Finset.univ.erase S.ambient, S.weight S.ambient M *
    ∫ π, spectralCoefficient E.outside M π * invariantCharacter E.ops M π f
      ∂E.families.spectralMeasure M

/-- The proper inducing measures within the unitary term. -/
def induced (f : L.Tests S.ambient) : ℂ :=
  ∑ M ∈ Finset.univ.erase S.ambient, S.weight S.ambient M *
    IntertwiningComparison.pairIntegral E.outside E.ops f M S.ambient

theorem weighted_absolute (M : S.Levi) (f : L.Tests S.ambient) :
    Integrable (fun π => ‖spectralCoefficient E.outside M π‖ *
      ‖invariantCharacter E.ops M π f‖) (E.families.spectralMeasure M) :=
  (RadiusComparison.expansion E.compare f).2 M

theorem induced_hasSum (M : S.Levi) (f : L.Tests S.ambient) :
    HasSum (E.outside.splitTerm E.ops S.ambient M f S.ambient)
      (IntertwiningComparison.pairIntegral E.outside E.ops f M S.ambient) :=
  (E.compare S.ambient f).comparison.hasSum_pair M S.ambient

theorem weighted_eq (f : L.Tests S.ambient) :
    invariantAt E.ops.transforms Q t f - E.unitary f = E.weighted f := by
  rw [invariantAt_split E.ops E.families.spectralMeasure (spectralCoefficient E.outside)
    (fun N K k x => (E.compare N x).comparison.integrable K k) Q t
    (fun N x => (E.compare N x).project.trans (E.compare N x).comparison.weighted)]
  exact add_sub_cancel_left _ _

open OutsideData

def diagonal (f : L.Tests S.ambient) : ℂ :=
  (E.labels.component S.ambient).discreteAt t (E.labels.level S.ambient)
    (componentTest E.labels S.ambient f)

def TraceAt (f : L.Tests S.ambient) : Prop :=
  ∀ σ : E.labels.Spherical S.ambient,
    σ.val.val.character (E.labels.component S.ambient).dg
      ((E.labels.level S.ambient).lift (componentTest E.labels S.ambient f)).val =
        E.ops.ordinary S.ambient (E.labels.inside S.ambient σ).val f

theorem induced_eq (f : L.Tests S.ambient)
    (he : (E.labels.component S.ambient).Estimated t
      ((E.labels.level S.ambient).lift (componentTest E.labels S.ambient f)))
    (htr : E.TraceAt f) : E.unitary f - E.diagonal f = E.induced f := by
  have h := IntertwiningComparison.invariant_split
    (fun N x => (E.compare N x).comparison) Q (fun N x => (E.compare N x).project) f he htr
  change invariantAt E.ops.transforms Q t f = E.diagonal f + E.induced f + E.weighted f at h
  have heq := E.weighted_eq f
  rw [h, sub_eq_iff_eq_add, add_comm (E.weighted f)] at heq
  rw [← add_right_cancel heq, add_sub_cancel_left]

end UnitaryExpansion
end Langlands.Stabilization.Ordinary.Spectral
