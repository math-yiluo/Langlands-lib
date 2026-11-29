import Langlands.AbelianScheme.CommutativeChevalleyReduction
import Langlands.AbelianScheme.CommutativeAffinenessFromRosenlicht
import Langlands.GroupScheme.CommutativeRosenlichtDichotomyProof

/-! # Chevalley's abelian quotient theorem for commutative groups -/

universe u

namespace Langlands.AbelianScheme

open GroupScheme

/-- A smooth quasi-compact connected commutative group over an algebraically
closed field has an abelian quotient with smooth connected affine kernel. -/
theorem commutativeChevalley : CommutativeChevalleyStatement.{u} :=
  commutativeChevalleyReduction
    (commutativeAffinenessCriterion_of_rosenlicht commutativeRosenlichtDichotomy)

end Langlands.AbelianScheme
