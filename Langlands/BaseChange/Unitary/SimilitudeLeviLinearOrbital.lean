import Langlands.BaseChange.Unitary.SimilitudeLeviLeadingClasses
import Langlands.BaseChange.Unitary.SimilitudeLeviLinearExpansion
import Langlands.BaseChange.Unitary.SimilitudeEtaleNormOrbits
import Langlands.BaseChange.OrbitalMeasureExistence

/-! # Spherical orbital functionals in a leading field chart -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

open MeasureTheory Langlands.GeneralLinear Langlands.Unramified Langlands.TraceFormula
open Langlands.JacquetLanglands (IsRegularSemisimple)

namespace Langlands.BaseChange.Unitary

attribute [local instance high] generalLinearBorel leftQuotientMeasurableSpace
attribute [local instance] generalLinear_borelSpace leftQuotient_borelSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_sigmaCompactSpace

namespace OrbitalMeasuresAt

variable {K : Type*} [Field K] [CharZero K] [TopologicalSpace K] [ValuativeRel K]
  [IsNonarchimedeanLocalField K] {k r : ℕ}

private local instance : T2Space K := (LocalFieldData.ofInstances K).fieldT2

local notation "KP" => CharZeroLocalField.padicField K
local notation "KT" => CharZeroLocalField.topologicalData K

/-- The measure data for the ordinary orbital integral of a leading block. -/
abbrev FieldOrbit (x : GeneralLinear k K) :=
  OrbitalMeasuresAt (MonoidHom.id _) (baseIntegralLinearHaar K k) x

variable {x : GeneralLinear k K} (hx : IsRegularSemisimple x) (m : FieldOrbit x)

omit [CharZero K] in
include hx in
theorem integrable_fieldOrbit (f : Langlands.HarmonicAnalysis.SchwartzBruhat (GeneralLinear k K)) :
    Integrable (twistedOrbitFunction (MonoidHom.id _) x f) m.quotient := by
  have := m.rightInvariant
  have : IsFiniteMeasureOnCompacts m.quotient := m.compatible.regular.toIsFiniteMeasureOnCompacts
  exact integrable_twistedOrbitFunction_of_isClosedEmbedding _ _ (isClosedEmbedding_glOrbit hx)
    _ f f.continuous f.hasCompactSupport

include hx in
/-- A regular block admits a reference centralizer and quotient measure. -/
theorem nonempty_fieldOrbit (D : UnramifiedEtaleCoordinates K) {σ : D.L ≃ₐ[K] D.L}
    {l : ℕ} (hσ : IsCyclicAlgebra σ l) : Nonempty (FieldOrbit x) := by
  let := D.isModuleTopology
  have ho := (orbitalMeasureExistence K D.L σ l k hσ
    (baseIntegralLinearHaar K k) (etaleIntegralLinearHaar D k)).1 x hx
  obtain ⟨κ, hκ, hr⟩ := ho.1
  obtain ⟨ν, hc⟩ := ho.2 κ
  exact ⟨⟨κ, ν, hκ, hr, hc⟩⟩

/-- Ordinary orbital evaluation on the spherical Hecke algebra. -/
def sphericalOrbital (hk : k = r + 1) : SphericalHeckeAlgebra KP r →ₗ[ℂ] ℂ := by
  subst k
  have hint (f : SphericalHeckeAlgebra KP r) : Integrable
      (twistedOrbitFunction (MonoidHom.id _) x (sphericalValue r f)) m.quotient := by
    have heq : sphericalValue r f = ⇑(suppliedSphericalTest KT r f) :=
      funext fun _ => (suppliedSphericalTest_apply KT r f _).symm
    rw [heq]
    exact integrable_fieldOrbit hx m _
  refine { toFun := fun f => orbitalIntegral x m.quotient (sphericalValue r f)
           map_add' := ?_, map_smul' := ?_ }
  · intro f g
    refine Eq.trans ?_ (integral_add (hint f) (hint g))
    apply integral_congr_ae
    filter_upwards with a
    induction a using Quotient.inductionOn with
    | h z => rfl
  · intro c f
    refine Eq.trans ?_ (integral_smul c (twistedOrbitFunction (MonoidHom.id _) x
      (sphericalValue r f)) (μ := m.quotient))
    apply integral_congr_ae
    filter_upwards with a
    induction a using Quotient.inductionOn with
    | h z => rfl

end OrbitalMeasuresAt

namespace UnramifiedSimilitudeDatum

open OrbitalMeasuresAt

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)
  (hE : IsField E.base.M) (w : E.base.unitary.W) {k r : ℕ}

local notation "K" => E.base.unitary.B w
local notation "D" => E.coefficientCoordinates hE w
local notation "σ" => E.coefficientGenerator hE w

private local instance : T2Space K := (E.base.unitary.localData w).fieldT2



set_option maxHeartbeats 1500000 in
/-- The functional annihilates each transferred leading test off the norm set. -/
theorem sphericalOrbital_transferred_eq_zero {x : GeneralLinear k (E.base.unitary.B w)}
    (hx : IsRegularSemisimple x) (m : FieldOrbit x) (hk : k = r + 1)
    (h : ¬ IsNorm σ E.degree x)
    (g : GeneralLinear k E.upper.M) :
    sphericalOrbital hx m hk (E.transferredLeadingTest hE w hk g) = 0 := by
  subst k
  have := m.haar
  have := m.rightInvariant
  exact (E.areConcordant_transferredLeadingTest hE w g).1 x hx h m.centralizer m.quotient m.compatible

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
