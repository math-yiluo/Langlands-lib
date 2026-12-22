import Langlands.Endoscopy.CoTempered.ReorderSections

/-! # Scalar tests of the convergent reordering integrals -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining MeasureTheory

universe g r v
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {D E : Parabolic G}
  {w : Lift D E} {π : SmoothRep.{0,g,v} ℂ D.M}

namespace StandardIntegral

/-- The comparison at a single ordered pair uses only the value of the
integral at that pair. -/
private def single (I : StandardIntegral w π) : SameLeviFamily D.M π.representation := by
  classical
  intro P Q
  by_cases h : P = D.toLevi ∧ Q = w.pullback
  · obtain ⟨rfl,rfl⟩ := h
    exact I.sameLevi
  · exact 0

private theorem single_eq (I : StandardIntegral w π) :
    I.single D.toLevi w.pullback = (1 : ℂ) • I.sameLevi := by
  rw [one_smul]
  simp [single]

variable [MeasurableSpace w.domain] [BorelSpace w.domain]

/-- The output of the scaled Weyl integral at the identity is determined
by scalar integration of source values against the smooth dual. -/
theorem value_iff (I : StandardIntegral w π) (closed : IsClosed (D.M : Set G))
    (c : ℂ) (f : D.sections π.representation) (y : π) :
    y = E.eval _ (c • I.weyl f) 1 ↔
      ∀ ℓ : SmoothDual π.representation, ℓ.val y =
        c * ∫ q : w.domain, ℓ.val (D.eval _ f (w.rep⁻¹ * (q.out : G))) ∂I.measure := by
  have eval (ℓ : SmoothDual π.representation) : ℓ.val (E.eval _ (c • I.weyl f) 1) =
      c * ∫ q : w.domain, ℓ.val (D.eval _ f (w.rep⁻¹ * (q.out : G))) ∂I.measure := by
    obtain ⟨F,hF,hi⟩ := I.realizes f 1
    change ℓ.val (c • E.eval _ (I.weyl f) 1) = _
    rw [map_smul, smul_eq_mul, ← (hi ℓ).2]
    congr 1
    apply integral_congr_ae
    filter_upwards with q
    have eq := hF q.out
    rw [Quotient.out_eq, mul_one] at eq
    exact congrArg ℓ.val eq
  constructor
  · rintro rfl
    exact eval
  · intro h
    apply smoothBidual_injective_of_compact_cofinal
      (Plancherel.StandardIntertwining.compactCofinal closed) π.representation π.isSmooth
    apply Subtype.ext
    apply LinearMap.ext
    intro ℓ
    exact (h ℓ).trans (eval ℓ).symm

end StandardIntegral

namespace MatchedReorder
variable [MeasurableSpace w.domain] [BorelSpace w.domain]
  (J : MatchedReorder w π) {F : Fiber.{g,r} G} (e : F.Identification)
  (a : F.P₂.act.Equiv (D.ind π.representation))

/-- The two scalar tests use the same quotient, measure and scalar. The
remaining tests identify the extension on the values of sections. -/
def ofCoefficients (closed : IsClosed (D.M : Set G))
    (a' : F.wP₂.act.Equiv (D.ind J.τ))
    (b : F.left.P₁.act.Equiv (E.ind (w.act π.representation)))
    (b' : F.right.P₁.act.Equiv (E.ind (w.act J.τ)))
    (left : ∀ f (ℓ : SmoothDual π.representation),
      ℓ.val (E.eval _ (b (F.left.reorder f)) 1) =
        J.scalar * ∫ q : w.domain, ℓ.val (D.eval _ (a f) (w.rep⁻¹ * (q.out : G))) ∂J.left.measure)
    (right : ∀ f (ℓ : SmoothDual J.τ),
      ℓ.val (E.eval _ (b' (F.right.reorder f)) 1) =
        J.scalar * ∫ q : w.domain, ℓ.val (D.eval _ (a' f) (w.rep⁻¹ * (q.out : G))) ∂J.left.measure)
    (two : ∀ f, D.eval _ (a (e.atTwo f)) 1 = J.Φ (D.eval _ (a' f) 1))
    (one : ∀ f, E.eval _ (b (e.atOne f)) 1 = J.Φ (E.eval _ (b' f) 1)) :
    J.Tests e a := by
  refine ⟨a', b, b', J.left.single, J.right.single, J.scalar, J.scalar, 1, 1,
    J.left.single_eq, J.right.single_eq, mul_one _, mul_one _, ?_, ?_, two, one⟩
  · intro f
    rw [J.left.normalized _ _ _ J.left.single_eq, mul_one]
    exact (J.left.value_iff closed _ _ _).mpr (left f)
  · intro f
    rw [J.right.normalized _ _ _ J.right.single_eq, mul_one]
    apply (J.right.value_iff closed _ _ _).mpr
    rw [J.same]
    exact right f

end MatchedReorder
end Langlands.Endoscopy.CoTempered.MainDiagram
