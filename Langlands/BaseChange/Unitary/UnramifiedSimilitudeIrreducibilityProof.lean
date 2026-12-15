import Langlands.BaseChange.Unitary.UnramifiedSimilitudeInducedCenterModelsProof
import Langlands.BaseChange.Unitary.InducedCenterIrreducibilityProof

/-! # Irreducibility for unramified similitude groups from induced-centre models -/

noncomputable section

namespace Langlands.BaseChange.Unitary

open PrincipalSeries

/-- `UnramifiedSimilitudeUnitaryPrincipalSeriesIrreducible` from rational Borel models with
induced centre and the induced-centre irreducibility statement for those models. -/
theorem unramifiedSimilitudeUnitaryPrincipalSeriesIrreducible
    {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n) :
    UnramifiedSimilitudeUnitaryPrincipalSeriesIrreducible D := by
  obtain ⟨⟨k, _, _, _, _, M, hM⟩, ⟨k', _, _, _, _, M', hM'⟩, hL, hL'⟩ :=
    unramifiedSimilitudeInducedCenterModels D
  refine ⟨(inducedCenterUnitaryPrincipalSeriesIrreducible M hM).1.1,
    (inducedCenterUnitaryPrincipalSeriesIrreducible M' hM').1.1, fun P => ?_, fun P => ?_⟩
  · obtain ⟨k, _, _, _, _, M, hM⟩ := hL P
    exact (inducedCenterUnitaryPrincipalSeriesIrreducible M hM).1.1
  · obtain ⟨k, _, _, _, _, M, hM⟩ := hL' P
    exact (inducedCenterUnitaryPrincipalSeriesIrreducible M hM).1.1

end Langlands.BaseChange.Unitary
