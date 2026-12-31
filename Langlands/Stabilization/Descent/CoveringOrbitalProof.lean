import Langlands.Stabilization.Descent.CoveringOrbital

/-! # Realizing all small orbital rows by the branch sum -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global Nonstandard Nonstandard.Local Endoscopy.SimultaneousTransfer Filter
open scoped Classical _root_.Topology Nonstandard.Local

/-- Choose branch representatives before passing from common regular rows
 to all measured rows at sufficiently small parameter. -/
theorem coveringOrbital : CoveringOrbitalStatement := by
  intro he hg F _ _ V P Q D G B N h a z
  obtain ⟨E, ⟨hl, hz, hs, hd, hctrl, hcoord⟩, ⟨heq, hcov⟩, hclass, hamb, hnear⟩ := h a
  obtain ⟨x, rfl⟩ := (B.R a).aux.kernel.mkQ_surjective z
  choose g hmatch using fun y => Matching.composite_exists _ _
    (E.stages.standard y) (E.stages.nonstandard y) (E.stages.down y x)
  let f : (B.R a).Y → ↥(tests (P a)) := fun y => g (E.branch.symm y)
  have hf (y : E.stages.Y) : f (E.branch y) = g y := by
    unfold f
    rw [Equiv.symm_apply_apply]
  refine ⟨f, ?_, ?_⟩
  · intro y
    obtain ⟨b, rfl⟩ := E.branch.surjective y
    rw [hf]
    exact hclass b x (g b) (hmatch b)
  have hexp := (he hg E.stages E.ambient E.factor (fun y => B.delta a (E.branch y))
    (fun y => N.index a (E.branch y)) hl hz hs hd E.near E.row hctrl hcoord).2 x
  let weightedAt (j : Row (D.triple a) (D.dg a) (D.dh a)) : Prop :=
    (D.data a).right.orbital j (N.second a ((B.R a).aux.classOf x)) =
      ∑ y, N.coefficient a y * (D.data a).left.orbital j (f y)
  have hsum : ∀ᶠ i in E.near, weightedAt (E.row i).child.val := by
    filter_upwards [heq, hamb x, hexp] with i hi hright hexpand
    rw [hi, hexpand] at hright
    unfold weightedAt
    refine hright.trans (Fintype.sum_equiv E.branch _ _ ?_)
    intro y
    rw [hs, hf]
    exact congrArg (_ * ·) (hmatch y ⟨(E.row i).child.val, (E.row i).child.property y⟩).symm
  filter_upwards [hcov {i | weightedAt (E.row i).child.val} hsum,
    hnear ((B.R a).aux.classOf x)] with c hc hm
  intro j hj
  obtain ⟨i, hi, hij⟩ := hc j hj
  change weightedAt (E.row i).child.val at hi
  rw [hij] at hi
  exact ⟨(hm j hj).trans hi, hi⟩

end Langlands.Stabilization.Descent
