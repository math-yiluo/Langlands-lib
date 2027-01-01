import Langlands.Endoscopy.Classification.LocalPrincipalRealized
import Langlands.Endoscopy.Classification.LocalPrincipalNormFamilyProof
import Langlands.Endoscopy.Classification.LocalPrincipalNormIncidenceProof
import Langlands.Endoscopy.Classification.LocalPrincipalIncidenceProof
import Langlands.Endoscopy.Classification.LocalPrincipalCosetsProof
import Langlands.Endoscopy.Classification.LocalPrincipalLiftsProof
import Langlands.Endoscopy.Classification.LocalPrincipalJacquetProof
import Langlands.Endoscopy.Classification.LocalPrincipalGeometricInductionProof
import Langlands.Endoscopy.Classification.LocalPrincipalReductionProof

/-! # Principal Aubert compatibility before using the tempered character identity -/

namespace Langlands.Endoscopy.Classification.LocalSystem
open PacketTable PacketTable.GLComparison PrincipalCuts SimultaneousTransfer
universe u v w i g r o a b d l

/-- The principal compatibility holds on every transferred virtual character
for the prescribed measured geometry and model of the ordinary duality. -/
theorem principalRealized : PrincipalRealizedStatement.{u,v,w,i,g,r,o,a,b,d,l} := by
  intro F _ _ _ _ _ W _ _ L K n U x h c p _ E H Y M Z e he hmodel geo
  obtain ⟨hθ, cut, rows, pres, hch⟩ :=
    geo.spec normRows normIncidence factorLine normFamily
  let := H.topology
  let := Z.connected_secondCountable e
  have ht : Function.Involutive ((L.transfer K).gl x).twist := by
    intro y
    obtain ⟨g, rfl⟩ := Y.target.surjective y
    rw [← Y.newTwist, ← Y.newTwist, hθ g]
  let A := Y.sharedRowsOver F Z e cut rows
  obtain ⟨hpres, hrep, _⟩ := pres.spec
  -- Coset descent gives simultaneous lifts of matching Levi tests.
  have hcos : A.data.CosetDescent :=
    principalIncidenceOver F A.data ht inferInstance hrep hch
  have hmatch := principalCosets Y A.data hcos
  have hJ := principalJacquet Y A.data (deepLifts Y A.data hpres hmatch)
  -- The same Levi rows are restrictions over F of the presenting rows.
  have hrow : A.data.RowDescent := by
    intro s hs t _ R hR
    obtain ⟨S, hS, hres⟩ := hR
    exact hres.lifts Bifactor.leviBifactor hS
  obtain ⟨ho, hg⟩ :=
    principalTrace A.data (A.data.traceCharts ht (fun q _ => A.unimodular q))
  have hI := principalInduction Y A.data hpres (principalDescent A.data hrow) ho hg
  exact principalReduction L U x h c Y A.data (A.normalized M he hmodel) hJ hI

end Langlands.Endoscopy.Classification.LocalSystem
