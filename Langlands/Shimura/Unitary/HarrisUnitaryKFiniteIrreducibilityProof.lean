import Langlands.Representation.Unitary.FiniteIsotypicAdmissibility
import Langlands.Representation.Unitary.IsotypicPolynomialIdentityAdmissibility
import Langlands.Shimura.Unitary.HarrisAdmissibleClosure
import Langlands.Shimura.Unitary.HarrisUnitaryIsotypicIdentity
import Langlands.Shimura.Unitary.HarrisUnitaryKFiniteIrreducibilityStatement
import Langlands.Shimura.Unitary.HarrisUnitaryKFiniteIrreducibilityProjection

/-! # Irreducibility of the compact-finite vectors for the Harris group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open MeasureTheory
open Langlands.Archimedean Langlands.LinearLieGroup FiniteVectors
open scoped Matrix.Norms.Operator

/-- The compact-finite irreducibility theorem follows from admissibility,
invariance of the closure, and recovery of its compact-finite vectors. -/
theorem harrisUnitaryKFiniteIrreducibility : HarrisUnitaryKFiniteIrreducibilityStatement := by
  intro n I _ _ d H _ _ _ π hinner hπ hirr W hW hfin hK hdiff x hx
  let : Fintype I := Fintype.ofFinite I
  let G := HarrisUnitaryGroup n I d
  let K := harrisUnitaryK n I d
  let : LocallyCompactSpace G := locallyCompactSpace_harrisUnitaryGroup
  let : SecondCountableTopology G := secondCountableTopology_subgroup G
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  have : μ.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  have hnontrivial : Nontrivial H := by
    obtain ⟨w, _, hw⟩ := W.ne_bot_iff.mp hW
    exact ⟨⟨w, 0, hw⟩⟩
  have hadm : Archimedean.IsAdmissible π K :=
    finiteIsotypicAdmissibility π K hinner hπ
      (IsotypicOccurrence.isotypicPolynomialIdentityAdmissibility μ K
        (harrisUnitaryIsotypicIdentity n I d μ) π hinner hπ ⟨hnontrivial, hirr⟩)
  let S : Subrepresentation (normCompactRepresentation K π) := ⟨W, fun k w hw => hK k w hw⟩
  obtain ⟨hinv, hrec⟩ := harrisAdmissibleClosure n I d H π hinner hπ hadm S hfin hdiff
  have hclosure : W.topologicalClosure = ⊤ := by
    rcases hirr W.topologicalClosure W.isClosed_topologicalClosure hinv with hbot | htop
    · exact (hW (le_bot_iff.mp (hbot ▸ W.le_topologicalClosure))).elim
    · exact htop
  exact hrec x (hclosure ▸ Submodule.mem_top) hx

end Langlands.Shimura
