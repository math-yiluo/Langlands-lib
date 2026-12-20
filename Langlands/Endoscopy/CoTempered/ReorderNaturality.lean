import Langlands.Endoscopy.GenericIntertwining.WeylProduct
import Mathlib.Analysis.Meromorphic.Order

/-! # Naturality of the reordering operator for matched twists -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology MeasureTheory GenericIntertwining

universe g v

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {A B : Parabolic G} {w : Lift A B}
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Deform both source representations by matched twists. Use the same
representative and the same scalar normalizer in the convergence region. -/
structure Reordering (w : Lift A B) (V : Type v) [AddCommGroup V] [Module ℂ V] where
  π : ℂ → Representation ℂ A.M V
  τ : ℂ → Representation ℂ A.M V
  Φ : ∀ z, (τ z).Equiv (π z)
  left : ∀ z, (A.ind (π z)).IntertwiningMap (B.ind (w.act (π z)))
  right : ∀ z, (A.ind (τ z)).IntertwiningMap (B.ind (w.act (τ z)))

namespace Reordering
variable (Y : Reordering w V)

/-- The same linear equivalence on the transported representation at the target. -/
def atTarget (z : ℂ) : (w.act (Y.τ z)).Equiv (w.act (Y.π z)) :=
  Representation.Equiv.mk (Y.Φ z).toLinearEquiv (fun m =>
    (Y.Φ z).isIntertwining' (w.levi.symm m))

abbrev first (z : ℂ) := (B.map (Y.atTarget z)).comp (Y.right z)
abbrev second (z : ℂ) := (Y.left z).comp (A.map (Y.Φ z))

/-- Integral definitions of each map in a common chamber, including the
normalization multiplying each convergent integral. -/
def Converges [MeasurableSpace w.domain] (μ : Measure w.domain) (a : ℂ → ℂ) : Prop :=
  ∃ z₀ : ℂ, ∀ᶠ z in 𝓝[≠] z₀, IsSmooth (Y.π z) ∧
    ∃ (J : (A.ind (Y.π z)).IntertwiningMap (B.ind (w.act (Y.π z))))
      (J' : (A.ind (Y.τ z)).IntertwiningMap (B.ind (w.act (Y.τ z)))),
      w.Realizes (Y.π z) μ J ∧ w.Realizes (Y.τ z) μ J' ∧
      (∀ f, Y.left z f = a z • J f) ∧ ∀ f, Y.right z f = a z • J' f

/-- Every section at zero has an extension giving meromorphic coefficients
for both composites, with the prescribed values at zero. -/
def Regular : Prop :=
  ∀ f : A.sections (Y.τ 0), ∃ h : ∀ z, A.sections (Y.τ z), h 0 = f ∧
    ∀ (x : G) (l : Module.Dual ℂ V),
      let p := fun z => l (B.eval _ (Y.first z (h z)) x)
      let q := fun z => l (B.eval _ (Y.second z (h z)) x)
      MeromorphicOn p Set.univ ∧ MeromorphicOn q Set.univ ∧ ContinuousAt p 0 ∧ ContinuousAt q 0

end Reordering

/-- The first naturality square after evaluation at the given parameter. -/
def ReorderNaturalityStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {A B : Parabolic G} {w : Lift A B}
    {V : Type v} [AddCommGroup V] [Module ℂ V] [MeasurableSpace w.domain]
    (Y : Reordering w V) (μ : Measure w.domain) (a : ℂ → ℂ),
    IsClosed (A.M : Set G) → Y.Converges μ a → Y.Regular →
    ∀ f, B.map (Y.atTarget 0) (Y.right 0 f) = Y.left 0 (A.map (Y.Φ 0) f)

end Langlands.Endoscopy.CoTempered.MainDiagram
