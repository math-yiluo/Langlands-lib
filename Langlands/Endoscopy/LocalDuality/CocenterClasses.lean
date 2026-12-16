import Langlands.Endoscopy.LocalDuality.FundamentalClasses
import Langlands.GroupScheme.Derived.CocenterQuotientStatement

/-! # Algebraic fundamental groups and the cocenter -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup

universe u

/-- A torus quotient by a simply connected derived subgroup induces an
isomorphism on the integral fundamental groups and on torsion coinvariants. -/
def CocenterClassesStatement : Prop :=
  TorusFundamentalStatement.{u} →
    ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
      (H D : GroupScheme (Spec (CommRingCat.of F))) (hH : IsConnectedReductive H)
      (d : D ⟶ H), IsDerivedSubgroup d → IsSimplyConnected D →
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
        (q : H ⟶ T.toGrp), RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) q →
        Function.Bijective (fundamentalGroupMap F K H T.toGrp hH
          hT.isConnectedReductive_of_fieldSplitting q) ∧
        Function.Bijective (reductiveClassesMap F K hH
          hT.isConnectedReductive_of_fieldSplitting q)

end Langlands.Endoscopy.LocalDuality
