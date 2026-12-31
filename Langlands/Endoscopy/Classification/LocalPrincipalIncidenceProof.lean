import Langlands.Endoscopy.Classification.LocalPrincipalClassLevels
import Langlands.Endoscopy.Classification.LocalPrincipalIncidenceLists
import Langlands.Endoscopy.Classification.LocalPrincipalShiftsProof
import Langlands.Endoscopy.Classification.LocalPrincipalTransportProof
import Langlands.Endoscopy.Classification.LocalPrincipalStrictProof
import Langlands.Endoscopy.Classification.LocalPrincipalChamberProof
import Langlands.Endoscopy.Classification.LocalPrincipalFamilyProof
import Langlands.Endoscopy.SimultaneousTransfer.LeviBifactorProof

/-! # From chamber incidence to normalized descent on cosets -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.GLComparison
open SimultaneousTransfer PrincipalCuts TwistedAubert
universe u v w i g r o a b d

/-- Recover principal coset descent over the base field of the two systems of
transfer factors, independently of the field of the general linear tests. -/
theorem principalIncidenceOver
    (F : Type b) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    (A : Y.PrincipalData) : Function.Involutive (D.gl x).twist →
    SecondCountableTopology (connected (B.group x)).X → Replete A.rows → A.ChambersOver F →
    (Y.ofRowsOver F A.ordinary A.descent A.cut A.rows).CosetDescent := by
  intro ht hn hp ha
  let _ := hn
  have hs := ha.scalar hp Bifactor.leviBifactor centralFamily Descent.chamber Descent.chamber
  apply principalShifts
  apply principalTransport Y
  exact hs.transport ht Descent.strictOrbit Descent.strictOrbit

/-- Use the given local field structure on the matrix coefficient field. -/
theorem principalIncidence : PrincipalIncidenceStatement.{u,v,w,i,g,r,o,a,b,d} := by
  intro W _ _ K B D x z p _ E H Y A ht hn hp ha
  let _ := H.topology
  let _ := H.valuativeRel
  let _ := H.localField
  exact principalIncidenceOver E.Carrier A ht hn hp ha

end Langlands.Endoscopy.Classification.PacketTable.GLComparison
