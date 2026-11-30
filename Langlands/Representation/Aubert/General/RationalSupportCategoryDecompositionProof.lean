import Langlands.Representation.Aubert.General.RationalSupportCategoryDecompositionFromWhole
import Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionProof

/-! # Renard VI.7.2 on the actual rational-point families: the support decomposition

Every smooth complex representation of the rational points of a connected
reductive group over a nonarchimedean local field is an internal direct sum of
subrepresentations lying in the actual support categories of the standard
Levis (Renard, Théorème VI.7.2, grouped by association classes). The proof
applies the published reduction of this statement to the first decomposition
of Renard VI.3.5 to the published proof of that decomposition at carrier
universe `max (u + 1) v`.
-/

noncomputable section

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- Renard, Théorème VI.7.2, on the actual rational-point families: for every
connected reductive group over every nonarchimedean local field, with its
canonical point topology, an actual maximal split torus, a generic cocharacter
and the displayed structural premises, every actual smooth representation of
carrier universe `max (u + 1) v` is the internal direct sum of
subrepresentations, indexed by the standard simple-root subsets, each lying in
the actual support category of its index. The field universe `u` and the
representation universe `v` are independent. -/
theorem rationalSupportCategoryDecomposition :
    RationalSupportCategoryDecompositionStatement.{u, v} :=
  rationalSupportCategoryDecomposition_of_wholeStatement.{u, v}
    CuspidalSupport.rationalWholeCuspidalCategoryDecomposition.{u, max (u + 1) v}

end Langlands.Aubert.General.RationalPointFamily
