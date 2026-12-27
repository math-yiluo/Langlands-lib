import Langlands.Endoscopy.Weighted.RaoCoverReduction
import Langlands.Endoscopy.Weighted.RaoChambersProof
import Langlands.Endoscopy.Weighted.RaoHeightsProof
import Langlands.Endoscopy.Weighted.RaoInverseProof
import Langlands.Endoscopy.Weighted.RaoRadicalProof
import Langlands.Endoscopy.Weighted.RaoLeviProof
import Langlands.Endoscopy.Weighted.RaoDomainProof
import Langlands.Endoscopy.Weighted.RaoRealizationProof
import Langlands.Endoscopy.Weighted.RaoPresentationProof
import Langlands.Endoscopy.Weighted.GradedWallsProof
import Langlands.Endoscopy.Weighted.RaoTerminalProof
import Langlands.Endoscopy.Weighted.DensityComponentsProof
import Langlands.Endoscopy.Weighted.DensityChartProof
import Langlands.Endoscopy.Weighted.DensityGalleryProof

namespace Langlands.Endoscopy.Weighted.Unramified

universe t e u v w z

theorem raoCover : RaoCoverStatement.{t,e,u,v,w,z} :=
  RaoCover.raoCover_of gradedWalls raoChambers raoHeights raoInverse raoRadical raoLeviStatement
    raoDomain_openDensity raoRealization raoPresentation raoTerminal densityComponents densityChart
    densityGallery

end Langlands.Endoscopy.Weighted.Unramified
