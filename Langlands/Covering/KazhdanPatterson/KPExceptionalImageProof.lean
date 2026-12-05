import Langlands.Covering.KazhdanPatterson.KPExceptionalImageJacquet
import Langlands.Covering.KazhdanPatterson.KPPrincipalBorelAdjunctionProof
import Langlands.Covering.KazhdanPatterson.KPIntertwiningRationalityProof
import Langlands.Covering.KazhdanPatterson.KPNormalizedWeylIntertwiningProof

/-! # Kazhdan–Patterson, Theorem I.2.9(a), (b), (e) -/

namespace Langlands.KazhdanPatterson

universe u

/-- Kazhdan–Patterson, Theorem I.2.9(a), (b) and (e): at an exceptional character, the image of
an absolutely convergent standard integral along a lift of the longest permutation is the
irreducible socle of the target principal series and the irreducible head of the source principal
series, and its normalized Borel Jacquet module is the torus representation of the twisted
character. -/
theorem kpExceptionalImage : KPExceptionalImageStatement.{u} :=
  kpExceptionalImage_of kpPrincipalBorelAdjunction.{u} kpIntertwiningRationality.{u}
    kpNormalizedWeylIntertwining.{u}

end Langlands.KazhdanPatterson
