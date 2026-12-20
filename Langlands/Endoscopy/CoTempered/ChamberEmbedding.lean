import Langlands.Endoscopy.CoTempered.DiagramSpecialization
import Langlands.Endoscopy.CoTempered.RawIntegral

/-! # Recovering the inducing embedding from the two columns -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining

universe g r m n

/-- Equality of the two values at the identity whenever the inputs have
equal values there characterizes descent to a single inducing embedding. -/
def ChamberEmbeddingStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [SecondCountableTopology G]
    {P L N : Subgroup G} {O : OuterParabolic P L N} (R : Reflection O)
    {F : Fiber.{g,r} G} (π : SmoothRep.{0,g,m} ℂ L) (σ : SmoothRep.{0,g,n} ℂ R.fine.M)
    (source : F.I.act.Equiv ((Reflection.outer O).ind π.representation))
    (target : F.wI.act.Equiv ((Reflection.outer O).ind (R.onOuter.act π.representation)))
    (source₀ : F.left.P₀.act.Equiv (R.inner.ind σ.representation))
    (target₀ : F.right.P₀.act.Equiv (R.inner.ind (R.onInner.act σ.representation))),
    (∀ f h, (source f).1.1 1 = (target h).1.1 1 →
      (source₀ (F.left.includeImage f)).1.1 1 = (target₀ (F.right.includeImage h)).1.1 1) ↔
    ∃! j : π.representation.IntertwiningMap (R.fine.inside σ).representation,
      Function.Injective j ∧
      (∀ f x, (source₀ (F.left.includeImage f)).1.1 x = (j ((source f).1.1 x)).1.1 1) ∧
      (∀ h x, (target₀ (F.right.includeImage h)).1.1 x = (j ((target h).1.1 x)).1.1 1)

end Langlands.Endoscopy.CoTempered.MainDiagram
