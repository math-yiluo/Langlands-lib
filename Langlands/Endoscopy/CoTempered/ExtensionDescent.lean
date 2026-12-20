import Langlands.Endoscopy.CoTempered.ReorderNaturality
import Langlands.Endoscopy.CoTempered.DiagramSpecialization

/-! # The extension on the sorted and maximal inductions -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open MeasureTheory GenericIntertwining
open scoped TensorProduct

universe g r v s t u z

namespace Fiber.Identification
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {F : Fiber.{g,r} G} (e : F.Identification)
  {P Q : Parabolic G} {w : Lift P Q} {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Coordinates for the four arrows at the reordering step. -/
structure ReorderModels (Y : Reordering w V) where
  source : F.P₂.act.Equiv (P.ind (Y.π 0))
  translatedSource : F.wP₂.act.Equiv (P.ind (Y.τ 0))
  target : F.left.P₁.act.Equiv (Q.ind (w.act (Y.π 0)))
  translatedTarget : F.right.P₁.act.Equiv (Q.ind (w.act (Y.τ 0)))
  left : ∀ f, target (F.left.reorder f) = Y.left 0 (source f)
  right : ∀ f, translatedTarget (F.right.reorder f) = Y.right 0 (translatedSource f)
  atTwo : ∀ f, source (e.atTwo f) = P.map (Y.Φ 0) (translatedSource f)
  atOne : ∀ f, target (e.atOne f) = Q.map (Y.atTarget 0) (translatedTarget f)

variable {S : Type s} [AddCommGroup S] [Module ℂ S] {T : Type t} [AddCommGroup T] [Module ℂ T]
  {U : Type u} [AddCommGroup U] [Module ℂ U] {Z : Type z} [AddCommGroup Z] [Module ℂ Z]

/-- Induction in stages on the two standard modules and tensor coordinates
on the inducing spaces of their respective quotients. -/
structure QuotientModels (q : S →ₗ[ℂ] U) (q₀ : T →ₗ[ℂ] Z)
    (A : Module.End ℂ S) (a : Module.End ℂ U) where
  slice : G → F.left.P₁.Sec →ₗ[ℂ] S ⊗[ℂ] T
  translatedSlice : G → F.right.P₁.Sec →ₗ[ℂ] S ⊗[ℂ] T
  value : F.I.levi ≃ₗ[ℂ] U ⊗[ℂ] Z
  translatedValue : F.wI.levi ≃ₗ[ℂ] U ⊗[ℂ] Z
  left : ∀ f x, value ((F.left.quotient f).1.1 x) = TensorProduct.map q q₀ (slice x f)
  right : ∀ f x, translatedValue ((F.right.quotient f).1.1 x) =
    TensorProduct.map q q₀ (translatedSlice x f)
  atOne : ∀ f x, slice x (e.atOne f) = TensorProduct.map A LinearMap.id (translatedSlice x f)
  atMaximal : ∀ f x, value ((e.atMaximal f).1.1 x) =
    TensorProduct.map a LinearMap.id (translatedValue (f.1.1 x))

end Fiber.Identification

/-- Naturality of both steps of the vertical arrow when the GL extension
on the standard module induces the prescribed extension on its quotient. -/
def ExtensionDescentStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {F : Fiber.{g,r} G} (e : F.Identification)
    {P Q : Parabolic G} {w : Lift P Q} {V : Type v} [AddCommGroup V] [Module ℂ V]
    [MeasurableSpace w.domain] (Y : Reordering w V) (μ : Measure w.domain) (b : ℂ → ℂ),
    IsClosed (P.M : Set G) → Y.Converges μ b → Y.Regular → Nonempty (e.ReorderModels Y) →
    ∀ {S : Type s} [AddCommGroup S] [Module ℂ S] {T : Type t} [AddCommGroup T] [Module ℂ T]
      {U : Type u} [AddCommGroup U] [Module ℂ U] {Z : Type z} [AddCommGroup Z] [Module ℂ Z]
      (q : S →ₗ[ℂ] U) (q₀ : T →ₗ[ℂ] Z) (A : Module.End ℂ S) (a : Module.End ℂ U),
      (∀ y, a (q y) = q (A y)) → Nonempty (e.QuotientModels q q₀ A a) → e.Natural

end Langlands.Endoscopy.CoTempered.MainDiagram
