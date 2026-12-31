import Langlands.Endoscopy.Classification.LocalPrincipalClassLevels
import Langlands.Endoscopy.Classification.LocalPrincipalStrictProof
import Langlands.Endoscopy.Classification.LocalPrincipalTranslatedFactorsProof

/-! # From rational class coverage to normalized orbit transport -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.GLComparison
open PrincipalCuts
universe u v w i g r o a b d

theorem principalClasses_of_inputs
    (hf : TranslatedFactorsStatement.{b,g,g,b,g})
    (hg : Descent.StrictOrbitStatement.{g,b}) (ho : Descent.StrictOrbitStatement.{g,g}) :
    PrincipalClassesStatement.{u,v,w,i,g,r,o,a,b,d} := by
  intro W _ _ K B D x z p _ E H Y A ht hcnt ha
  exact (ha.scalar hf).transport ht hg ho

theorem principalClasses : PrincipalClassesStatement.{u,v,w,i,g,r,o,a,b,d} :=
  principalClasses_of_inputs translatedFactors Descent.strictOrbit Descent.strictOrbit

end Langlands.Endoscopy.Classification.PacketTable.GLComparison
