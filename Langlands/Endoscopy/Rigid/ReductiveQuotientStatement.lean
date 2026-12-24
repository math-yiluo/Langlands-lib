import Langlands.Endoscopy.Rigid.Abelianized
import Langlands.GroupScheme.Rational.RootSubgroupStructureStatement
import Langlands.GroupScheme.CentralIsogeny.Basic

/-! # The quotient `Ḡ = G/Z` of an object of `𝓡` in characteristic zero

For an object `[Z → G]` of Kaletha's category `𝓡` (Kaletha 2016, §3.2) recorded as a
`ReductiveObject` over a field `F` of characteristic zero, the point conditions of
`ReductiveObject.IsValid` over a separable closure `K` of `F` determine the quotient
`q : G → Ḡ` scheme-theoretically: `q` is an fppf quotient of `G` by the subgroup functor of
`Z`, and `q` is a central isogeny. -/

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

/-- Over a field `F` of characteristic zero with separable closure `K`, for every object
`X = [Z → G]` of `𝓡` with `q : G → Ḡ` satisfying `ReductiveObject.IsValid` over `K`, the
morphism `q` is flat, surjective and locally of finite presentation, the range of the
inclusion of its scheme-theoretic kernel is the range of `z : Z → G` as subgroup functors of
`G` (so `Ḡ = G/Z`, Kaletha 2016, §5.1), and `q` is a central isogeny. -/
def ReductiveQuotientStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [CharZero F] [Algebra F K] [IsSepClosure F K]
    (X : ReductiveObject F), X.IsValid K →
      GroupScheme.RelativeRoot.IsFppfQuotient (GroupScheme.SubgroupFunctor.range X.z) X.q ∧
        GroupScheme.IsCentralIsogeny X.q

end Langlands.Endoscopy.Rigid
