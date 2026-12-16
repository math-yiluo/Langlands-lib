import Langlands.Endoscopy.LocalDuality.CocenterClasses
import Langlands.Endoscopy.LocalDuality.CocenterH1
import Langlands.Endoscopy.LocalDuality.TorusDuality

/-! # The local invariant for groups with simply connected derived subgroup -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

/-- Test an invariant by all maps to tori, including any cocenter projection.
The tests use the class map normalized by the evaluation cup. -/
def HasCocenterInvariant (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (H : GroupScheme (Spec (CommRingCat.of F))) (hH : IsConnectedReductive H)
    (x : SchemeH1 F K H) (a : ReductiveClasses F K H hH) : Prop :=
  ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (q : H ⟶ T.toGrp) (d : TorusH1 F K T ≃* TorusClasses F K T), IsTorusClassMap F K T d →
      reductiveClassesMap F K hH hT.isConnectedReductive_of_fieldSplitting q a =
        torusToReductive F K T hT (d (schemeH1Map F K q x))

/-- For groups with simply connected derived subgroup the torus tests give a
unique invariant and distinguish cohomology classes. -/
def CocenterInvariantStatement : Prop :=
  TorusDualityStatement.{u} → TorusFundamentalStatement.{u} → CocenterClassesStatement.{u} →
  LocalCocycleComparisonStatement.{u} → CocenterH1Statement.{u} →
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (H : GroupScheme (Spec (CommRingCat.of F))) (hH : IsConnectedReductive H),
    HasSimplyConnectedDerivedGroup H →
    (∀ x : SchemeH1 F K H, ∃! a, HasCocenterInvariant F K H hH x a) ∧
    ∀ (x y : SchemeH1 F K H) (a : ReductiveClasses F K H hH),
      HasCocenterInvariant F K H hH x a → HasCocenterInvariant F K H hH y a → x = y

end Langlands.Endoscopy.LocalDuality
