import Langlands.Endoscopy.LocalDuality.CocenterInvariant
import Langlands.Endoscopy.LocalDuality.ZExtensionLift
import Langlands.Endoscopy.LocalDuality.ZExtensionRefinement
import Langlands.Endoscopy.LocalDuality.ZExtensionClasses

/-! # Descent of the local cohomological invariant along z-extensions -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

/-- Push the cocenter invariant of a lift through a z-extension to the
original group. Both the extension and the lift may depend on the class. -/
def HasReductiveInvariant (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (x : SchemeH1 F K G) (a : ReductiveClasses F K G hG) : Prop :=
  ∃ (z : ZExtension G) (y : SchemeH1 F K z.H)
    (b : ReductiveClasses F K z.H z.isZExtension.source_reductive),
    schemeH1Map F K z.p y = x ∧
    HasCocenterInvariant F K z.H z.isZExtension.source_reductive y b ∧
    reductiveClassesMap F K z.isZExtension.source_reductive hG z.p b = a

/-- The graph defines a natural injection, normalized on tori by the
local evaluation cup. -/
def ReductiveInvariant : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K],
    (∀ (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
      (∀ x : SchemeH1 F K G, ∃! a, HasReductiveInvariant F K G hG x a) ∧
      (∀ (x y : SchemeH1 F K G) (a : ReductiveClasses F K G hG),
        HasReductiveInvariant F K G hG x a → HasReductiveInvariant F K G hG y a → x = y) ∧
      ∀ (H : GroupScheme (Spec (CommRingCat.of F))) (hH : IsConnectedReductive H)
        (f : G ⟶ H) (x : SchemeH1 F K G) (a : ReductiveClasses F K G hG),
        HasReductiveInvariant F K G hG x a →
          HasReductiveInvariant F K H hH (schemeH1Map F K f x)
            (reductiveClassesMap F K hG hH f a)) ∧
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
      (d : TorusH1 F K T ≃* TorusClasses F K T), IsTorusClassMap F K T d →
      ∀ x : TorusH1 F K T, HasReductiveInvariant F K T.toGrp hT.isConnectedReductive_of_fieldSplitting
        x (torusToReductive F K T hT (d x))

/-- Descent from the simply connected derived case and the z-extension lemmas. -/
def ReductiveInvariantStatement : Prop :=
  TorusDualityStatement.{u} → TorusFundamentalStatement.{u} → CocenterClassesStatement.{u} →
  LocalCocycleComparisonStatement.{u} → CocenterH1Statement.{u} →
  CocenterInvariantStatement.{u} → RegularZExtensionStatement.{u} → ZExtensionLiftStatement.{u} →
  ZExtensionRefinementStatement.{u} → ZExtensionClassesStatement.{u} → ReductiveInvariant.{u}

end Langlands.Endoscopy.LocalDuality
