import Langlands.Endoscopy.CoTempered.ExtensionDescent
import Langlands.Endoscopy.CoTempered.PairedExtension

/-! # The maximal arrow of the classical diagram in paired coordinates -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Langlands.Endoscopy.Classification PairedExtension GenericIntertwining MeasureTheory Parameter
open scoped TensorProduct

universe u v w i g r o a t h

variable {W : Type u} [Group W] [TopologicalSpace W]
  {K K' : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
  {C : PacketTable.{u,v,w,i,g,r,o} K'} {x : Key K} {y : Key K'}
  {G : LocalGroup.{g}} {D : C.Transfers.{u,v,w,i,g,r,o,a}}

set_option maxHeartbeats 800000 in
/-- The two maximal inductions in the product coordinates of the paired
extension. The normalized part and the inducing isomorphism are represented
separately. The two quotient formulas use the same residual projection. -/
structure PairedModels {F : Fiber.{g,r} G.X} (e : F.Identification)
    (M : Model B x G (D.gl y).glGroup (D.gl y).rep) (c : (B.packet x).Support)
    (S : Standard D y) {T : Type t} [AddCommGroup T] [Module ℂ T]
    (q₀ : T →ₗ[ℂ] (B.group x).model c.val) where
  source : F.I.act.Equiv (M.inducing c).act
  target : F.wI.act.Equiv (M.P.ind ((levi B x (D.gl y).rep c).comp M.w.act.symm.toMonoidHom))
  normalized : ∀ f, target (F.maximal f) = (M.op c).normalized (source f)
  extension : ∀ f, source (e.atMaximal f) = M.atMaximal c (target f)
  value : F.I.levi ≃ₗ[ℂ] (D.gl y).glGroup.model (D.gl y).rep ⊗[ℂ] (B.group x).model c.val
  translatedValue : F.wI.levi ≃ₗ[ℂ] (D.gl y).glGroup.model (D.gl y).rep ⊗[ℂ] (B.group x).model c.val
  eval : ∀ f z, (source f).1.1 z = value (f.1.1 z)
  translatedEval : ∀ f z, (target f).1.1 z = translatedValue (f.1.1 z)
  slice : G.X → F.left.P₁.Sec →ₗ[ℂ] S.V ⊗[ℂ] T
  translatedSlice : G.X → F.right.P₁.Sec →ₗ[ℂ] S.V ⊗[ℂ] T
  left : ∀ f z, (source (F.left.quotient f)).1.1 z =
    TensorProduct.map S.q.toLinearMap q₀ (slice z f)
  right : ∀ f z, (target (F.right.quotient f)).1.1 z =
    TensorProduct.map S.q.toLinearMap q₀ (translatedSlice z f)
  atOne : ∀ f z, slice z (e.atOne f) =
    TensorProduct.map S.T.op.toLinearMap LinearMap.id (translatedSlice z f)

/-- Specialize the product formula of Lemma 6.3.1 to the reflection,
and descend the standard-module operator to the paired one. -/
def PairedDescentStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W]
    {K K' : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {C : PacketTable.{u,v,w,i,g,r,o} K'} (D₀ : B.Transfers.{u,v,w,i,g,r,o,a})
    (x : Key K) (G : LocalGroup.{g}) [NonarchimedeanGroup G.X]
    (D : C.Transfers.{u,v,w,i,g,r,o,a}) (y : Key K'),
    Formulas D₀ x G D y →
    ∀ k : (B.packet x).Occ,
    let c := (B.packet x).toSupport k
    weight B x c ≠ 0 →
    ∀ (M : Model B x G (D.gl y).glGroup (D.gl y).rep) (S : Standard D y),
      ReflectionIdentity D y M → Function.Injective (M.op c).normalized →
      ∀ {F : Fiber.{g,r} G.X} (e : F.Identification)
        {T : Type t} [AddCommGroup T] [Module ℂ T] (q₀ : T →ₗ[ℂ] (B.group x).model c.val)
        (A : PairedModels e M c S q₀)
        {P Q : Parabolic G.X} {w₂ : Lift P Q} {V : Type h} [AddCommGroup V] [Module ℂ V]
        [MeasurableSpace w₂.domain] (Y : Reordering w₂ V) (μ : Measure w₂.domain) (b : ℂ → ℂ),
        IsClosed (P.M : Set G.X) → Y.Converges μ b → Y.Regular → Nonempty (e.ReorderModels Y) →
        e.Natural ∧ Function.Injective F.maximal ∧ ∀ f, A.source (e.paired f) = M.paired c (A.source f)

end Langlands.Endoscopy.CoTempered.MainDiagram
