import Langlands.Endoscopy.CoTempered.ReflectionInverseOn
import Langlands.Endoscopy.GenericIntertwining.NormalizedInverseOnProof

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ReflectionInverseOn
open Filter _root_.Topology
open Langlands.Endoscopy.GenericIntertwining
open Langlands.Endoscopy.CoTempered.MaximalReflection

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V] {D : Parabolic G}

theorem sections_ext {σ : Representation ℂ D.M V} {f f' : D.sections σ}
    (h : ∀ x, D.eval σ f x = D.eval σ f' x) : f = f' :=
  Subtype.ext (Subtype.ext (funext h))

theorem eval_cast {σ τ : Representation ℂ D.M V} (h : σ = τ) (f : D.sections σ) (x : G) :
    D.eval τ (h ▸ f) x = D.eval σ f x := by
  subst h; rfl

omit [LocallyCompactSpace G] in
theorem act_of_rep_eq_one {w : Lift D D} (hw : w.rep = 1) (σ : Representation ℂ D.M V) :
    w.act σ = σ := by
  have hl : ∀ m : D.M, w.levi m = m := by
    intro m
    apply Subtype.ext
    show w.rep * (m : G) * w.rep⁻¹ = m
    rw [hw, one_mul, inv_one, mul_one]
  have hs : ∀ m : D.M, w.levi.symm m = m := by
    intro m
    apply w.levi.injective
    exact (w.levi.apply_symm_apply m).trans (hl m).symm
  ext m v
  show σ (w.levi.symm m) v = σ m v
  rw [hs]

/-- The inverse law for the maximal reflection from the restricted same-Levi inverse
specialization. -/
theorem of_normalizedInverseOn (hinv : NormalizedInverseOnStatement.{u, v}) :
    ReflectionInverseOnStatement.{u, v} := by
  intro G _ _ _ _ V _ _ D ls ε hw π e R R' b w w' p p' F F' F'' κ₁ κ₂ κ₃ hw1 hw1' h
  filter_upwards [h] with s ⟨hF, hF1, hF', hF'1, hc, hc', hl, hl', hI1, hI2⟩
  have inv1 := hinv p (π s) (F s) (F' s) (κ₁ s) (κ₂ s) hw1 hF hF1
    (hc _ _ D.toLevi b.pullback (titsLift D ls ε hw).transports_pullback p.transports_pullback) hl
  have inv2 := hinv p' ((titsLift D ls ε hw).act (π s)) (F' s) (F'' s) (κ₂ s) (κ₃ s) hw1' hF'
    hF'1 (hc' _ _ D.toLevi (titsLift D ls ε hw).pullback b.transports_pullback
      p'.transports_pullback) hl'
  -- left inverse
  have left : ∀ f, R' s (e s • R s f) = f := by
    intro f
    apply sections_ext
    intro x
    rw [hI2, hI1 f]
    exact inv1 f x
  refine ⟨left, ?_⟩
  -- the cast from `I_P(π_s)` to `I_P(b̃ãπ_s)`
  have hEq : π s = b.act ((titsLift D ls ε hw).act (π s)) :=
    (act_of_rep_eq_one hw1 (π s)).symm.trans (p.act (π s))
  let Φ : D.sections (π s) → G → V := fun f x =>
    D.eval ((titsLift D ls ε hw).act (b.act ((titsLift D ls ε hw).act (π s))))
      ((titsLift D ls ε hw).normalizedOperator (b.act ((titsLift D ls ε hw).act (π s)))
        (F'' s) (κ₃ s) (hEq ▸ f)) x
  have hA : ∀ g, Φ (R' s g) = D.eval ((titsLift D ls ε hw).act (π s)) g := by
    intro g
    have hc₁ : (hEq ▸ R' s g : D.sections (b.act ((titsLift D ls ε hw).act (π s)))) =
        b.normalizedOperator ((titsLift D ls ε hw).act (π s)) (F' s) (κ₂ s) g := by
      apply sections_ext
      intro x
      rw [eval_cast, hI2]
    funext x
    simp only [Φ]
    rw [hc₁]
    exact inv2 g x
  have hB : ∀ f, Φ f = D.eval ((titsLift D ls ε hw).act (π s)) (e s • R s f) := by
    intro f
    rw [← hA, left]
  intro g
  apply sections_ext
  intro x
  rw [← hB, hA]

/-- The two normalized reflection operators are mutual inverses near the puncture
under the specified same-Levi relations and the two operator identifications. -/
theorem reflectionInverseOn : ReflectionInverseOnStatement.{u, v} :=
  of_normalizedInverseOn Langlands.Endoscopy.GenericIntertwining.normalizedInverseOn

end Langlands.Endoscopy.CoTempered.ReflectionInverseOn
