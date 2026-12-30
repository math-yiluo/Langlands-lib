import Langlands.Endoscopy.Weighted.FacetWildComparison
import Langlands.Endoscopy.Weighted.FacetNonTameSupportProof
import Langlands.Endoscopy.Weighted.FacetOriginDescent
import Langlands.Endoscopy.Weighted.FacetOriginParametersProof

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u u'

theorem nonTameImage : NonTameImageStatement.{i,x,y,r,u,u'} :=
  nonTameImage_of_support nonTameSupport nonTameSupport
    (originSurjective_of_parameters OriginFibre.tameParametersStatement)
    (originSurjective_of_parameters OriginFibre.tameParametersStatement)

end Langlands.Endoscopy.Weighted.Facet
