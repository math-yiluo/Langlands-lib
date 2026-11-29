import Langlands.HarmonicAnalysis.UnitConjugation.PairingHaar
import Langlands.HarmonicAnalysis.UnitConjugation.TraceFormPairing
import Langlands.HarmonicAnalysis.UnitConjugation.UnitHaarAutomorphism
import Langlands.Representation.Unitary.CentralQuotientForm

/-! # Unimodularity of the units of a local semisimple algebra -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory MeasureTheory.Measure
open Langlands.Haar

universe u v

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]

include F in
/-- The invariant nondegenerate trace pairing forces the determinant of conjugation to
have square one, so the group Haar modulus of conjugation is one. -/
theorem unitConjugationHaarChar_eq_one [LocallyCompactSpace Aˣ] (g : Aˣ) :
    mulEquivHaarChar (conjugationContinuousMulEquiv g) = 1 := by
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  rw [mulEquivHaarChar_units_eq_det (conjugationContinuousMulEquiv g)
    (conjugationLinearEquiv F g) fun _ => rfl]
  have hsq : LinearEquiv.det (conjugationLinearEquiv F g) ^ 2 = 1 := by
    rw [pow_two]
    exact det_conjugationLinearEquiv_mul_self
      (isInvariantPairing_traceFormPairing (F := F) (A := A)) g
  apply (sq_eq_sq₀ zero_le zero_le).mp
  simpa only [map_pow, map_one, one_pow] using congrArg (distribHaarChar F) hsq

/-- Every regular Haar measure on the units of a finite-dimensional semisimple
local algebra of characteristic zero is right invariant. -/
def UnitGroupUnimodularityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
    [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    (μ : Measure Aˣ) [μ.IsHaarMeasure] [μ.Regular], μ.IsMulRightInvariant

theorem unitGroupUnimodularity : UnitGroupUnimodularityStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ _ _ _ _ _ μ _ _
  let : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  let : T2Space F := LocalFieldTopology.t2Space F
  let : LocallyCompactSpace Aˣ :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)).locallyCompactSpace
  exact isMulRightInvariant_of_conjugationHaarChar_eq_one (unitConjugationHaarChar_eq_one F) μ

end Langlands.HarmonicAnalysis.UnitConjugation
