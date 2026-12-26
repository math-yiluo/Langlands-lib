import Langlands.Endoscopy.CoTempered.StarTests
import Langlands.Endoscopy.CoTempered.StarReductionProof
import Langlands.Endoscopy.CoTempered.StarSelectProof
import Langlands.Endoscopy.CoTempered.HighlyNonTemperedProof
import Langlands.Endoscopy.CoTempered.GoodPartReductionProof
import Langlands.Endoscopy.Parameter.SumGammaProof
import Langlands.Endoscopy.CoTempered.StarPacketFamilyProof
import Langlands.Endoscopy.CoTempered.StarInductionProof
import Langlands.Endoscopy.CoTempered.StarChainProof
import Langlands.Endoscopy.CoTempered.StarScalarProof
import Langlands.Endoscopy.CoTempered.StarGoodBlocksProof
import Langlands.Endoscopy.CoTempered.GoodPartValuesProof
import Langlands.Endoscopy.CoTempered.StarMixedActionProof
import Langlands.Endoscopy.CoTempered.OneBlockProof
import Langlands.Endoscopy.CoTempered.StarSummandProof
import Langlands.Endoscopy.CoTempered.StarDiagramProof
import Langlands.Endoscopy.CoTempered.SelectedApplicationProof
import Langlands.Endoscopy.CoTempered.SelectedStandardProof
import Langlands.Endoscopy.CoTempered.ClassicalDiagramProof

/-! # The reductions and diagram results of the one-block argument hold -/

namespace Langlands.Endoscopy.CoTempered

universe u g r i o w t v k a l d e h f b j m n

/-- Every field of `StarLemmas` is a proved statement of the Library, at all
universe levels. -/
theorem starLemmas : StarLemmas.{u,g,r,i,o,w,t,v,k,a,l,d,e,h,f,b,j,m,n} where
  reduction := starReduction
  select := starSelect
  existence := highlyNonTemperedExistence
  removal := goodPartReduction
  gamma := Parameter.sumGamma
  induction := ⟨starPacketFamily, starInduction⟩
  chain := starChain
  scalar := starScalar
  good := starGoodBlocks
  values := goodPartValues
  mixed := starMixedAction
  one := oneBlock
  summand := starSummand
  diagram := starDiagram
  image := selectedApplication
  standard := selectedStandard
  classicalDiagram := MainDiagram.classicalDiagram

end Langlands.Endoscopy.CoTempered
