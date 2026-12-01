import Langlands.Representation.Aubert.General.SupportCategoryInductionJacquetReduction
import Langlands.Representation.Aubert.General.RationalSupportCategoryDecompositionProof
import Langlands.Representation.Aubert.General.RationalCuspidalSupportAssociationProof
import Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionProof

/-! # Renard VI.7.2 and VI.7.3 on the actual rational-point families: support stability under `i_K ∘ r_K`

For every connected reductive group over a nonarchimedean local field, every
actual smooth complex representation `E` in the actual support category
`Alg({I})` of a standard Levi is sent into the same `Alg({I})` by actual
normalized induction after actual normalized Jacquet restriction along every
standard Levi `K` (Renard, Théorème VI.7.2 and Proposition VI.7.3). The proof
applies the published reduction of this statement to the support
decomposition (Renard VI.7.2), the whole-category cuspidal decomposition
(Renard VI.3.5) and the association of cuspidal data (Renard VI.5.4), each
of which is a published theorem.
-/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- Renard, Théorème VI.7.2 and Proposition VI.7.3, on the actual
rational-point families: for every nonarchimedean local field, every connected
reductive group scheme, every maximal split torus and generic cocharacter, under
the displayed premises of the statement, every actual smooth complex
representation of carrier universe `max (u + 1) v` in the actual support
category `Alg({I})` is sent into `Alg({I})` by the actual normalized functor
`inductionJacquetFunctor` of every standard `K`. The field universe `u` and the
representation universe `v` are independent. -/
theorem rationalSupportCategoryInductionJacquet :
    RationalSupportCategoryInductionJacquetStatement.{u, v} :=
  rationalSupportCategoryInductionJacquetReduction.{u, v}
    rationalSupportCategoryDecomposition.{u, v}
    CuspidalSupport.rationalWholeCuspidalCategoryDecomposition.{u, max (u + 1) v}
    rationalCuspidalSupportAssociation.{u, v}

end Langlands.Aubert.General.RationalPointFamily
