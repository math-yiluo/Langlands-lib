import Langlands.Geometry.Building.KPMinimalCongruentCentralizerOrderProof
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerZeroProof
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadApartmentIndependenceProof
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerIndependenceProof
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerAxiomsProof
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerOpenProof
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerDoubleRootProof
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerWeaklyInducedProof
import Langlands.Geometry.Building.KPMinimalCongruentStandardCentralizerComparisonProof

/-! # Proof: the statements on the KP §9.8 filtration `Z(F)_r` -/

universe u

namespace Langlands.Geometry.Building

/-- **The statements on `Z(F)_r`** (Kaletha–Prasad §9.8 with the minimal congruent torus
filtration): the conjunction of the order properties, `Z(F)_0 = Z(F)^0`, the apartment
independence over `K`, the independence of the special-torus lift, the filtration axioms,
openness, the double-root condition, the weakly induced comparison and the comparison with
the standard filtration. -/
theorem minimalCongruentCentralizerStatements : MinimalCongruentCentralizerStatements.{u} :=
  ⟨minimalCongruentCentralizerOrder, minimalCongruentCentralizerZero,
    minimalCongruentMoyPrasadApartmentIndependence, minimalCongruentCentralizerIndependence,
    minimalCongruentCentralizerAxioms, minimalCongruentCentralizerOpen,
    minimalCongruentCentralizerDoubleRoot, minimalCongruentCentralizerWeaklyInduced,
    minimalCongruentStandardCentralizerComparison⟩

end Langlands.Geometry.Building
