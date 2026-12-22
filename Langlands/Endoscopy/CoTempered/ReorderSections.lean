import Langlands.Endoscopy.CoTempered.MatchedReorder

/-! # The two reordering operators in inducing coordinates -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.MatchedReorder
open GenericIntertwining

universe g r v
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {D E : Parabolic G}

private theorem sections_eq {V : Type v} [AddCommGroup V] [Module ℂ V]
    {A : Type r} [AddCommGroup A] [Module ℂ A] {ρ : Representation ℂ G A}
    {σ : Representation ℂ D.M V} (l r : ρ.IntertwiningMap (D.ind σ))
    (h : ∀ f, D.eval σ (l f) 1 = D.eval σ (r f) 1) (f : A) : l f = r f := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  have hl : l (ρ x f) = D.ind σ x (l f) := LinearMap.congr_fun (l.isIntertwining' x) f
  have hr : r (ρ x f) = D.ind σ x (r f) := LinearMap.congr_fun (r.isIntertwining' x) f
  have he := h (ρ x f)
  rw [hl, hr] at he
  change D.eval σ (l f) (1 * x) = D.eval σ (r f) (1 * x) at he
  rwa [one_mul] at he

variable {w : Lift D E} [MeasurableSpace w.domain] {π : SmoothRep.{0,g,v} ℂ D.M}
  (J : MatchedReorder w π) {F : Fiber.{g,r} G} (e : F.Identification)
  (a : F.P₂.act.Equiv (D.ind π.representation))

/-- Independent coordinates for the four inductions. Each arrow is tested
at the identity against its own normalized operator. The inducing extension
must be the same on the two sides of the change of parabolic. -/
structure Tests where
  a' : F.wP₂.act.Equiv (D.ind J.τ)
  b : F.left.P₁.act.Equiv (E.ind (w.act π.representation))
  b' : F.right.P₁.act.Equiv (E.ind (w.act J.τ))
  R : SameLeviFamily D.M π.representation
  R' : SameLeviFamily D.M J.τ
  κ : ℂ
  κ' : ℂ
  c : ℂ
  c' : ℂ
  hl : R D.toLevi w.pullback = c • J.left.sameLevi
  hr : R' D.toLevi w.pullback = c' • J.right.sameLevi
  sl : κ * c = J.scalar
  sr : κ' * c' = J.scalar
  left : ∀ f, E.eval _ (b (F.left.reorder f)) 1 =
    E.eval _ (w.normalizedOperator π.representation R κ (a f)) 1
  right : ∀ f, E.eval _ (b' (F.right.reorder f)) 1 =
    E.eval _ (w.normalizedOperator J.τ R' κ' (a' f)) 1
  two : ∀ f, D.eval _ (a (e.atTwo f)) 1 = J.Φ (D.eval _ (a' f) 1)
  one : ∀ f, E.eval _ (b (e.atOne f)) 1 = J.Φ (E.eval _ (b' f) 1)

namespace Tests
variable {J e a} (B : J.Tests e a)

def models : e.ReorderModels J.family := by
  refine J.models e a B.a' B.b B.b' B.R B.R' B.hl B.hr B.sl B.sr ?_ ?_ ?_ ?_
  · exact sections_eq (B.b.toIntertwiningMap.comp F.left.reorder)
      ((w.normalizedOperator π.representation B.R B.κ).comp a.toIntertwiningMap) B.left
  · exact sections_eq (B.b'.toIntertwiningMap.comp F.right.reorder)
      ((w.normalizedOperator J.τ B.R' B.κ').comp B.a'.toIntertwiningMap) B.right
  · intro f x
    have he := sections_eq (a.toIntertwiningMap.comp e.atTwo.toIntertwiningMap)
      ((D.map J.Φ).comp B.a'.toIntertwiningMap) B.two f
    exact congrArg (fun h => D.eval π.representation h x) he
  · intro f x
    have he := sections_eq (B.b.toIntertwiningMap.comp e.atOne.toIntertwiningMap)
      ((E.map (J.family.atTarget 0)).comp B.b'.toIntertwiningMap) B.one f
    exact congrArg (fun h => E.eval (w.act π.representation) h x) he

theorem source : B.models.source = a := rfl

end Tests
end Langlands.Endoscopy.CoTempered.MainDiagram.MatchedReorder
