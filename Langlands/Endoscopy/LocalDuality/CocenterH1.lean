import Langlands.Endoscopy.LocalDuality.TorusCup
import Langlands.Endoscopy.LocalDuality.FiniteRecovery
import Langlands.GroupScheme.Derived.CocenterQuotientStatement

/-! # Local cohomology of the cocenter projection -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme

universe u

/-- The cocenter detects equality of locally constant cohomology classes
when the derived group is simply connected. -/
def CocenterH1Statement : Prop :=
  LocalCocycleComparisonStatement.{u} →
    ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
      (H D : GroupScheme (Spec (CommRingCat.of F))) (d : D ⟶ H),
      IsConnectedReductive H → IsDerivedSubgroup d → IsSimplyConnected D →
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
        ∀ q : H ⟶ T.toGrp, RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) q →
          Function.Injective (schemeH1Map F K q)

end Langlands.Endoscopy.LocalDuality
