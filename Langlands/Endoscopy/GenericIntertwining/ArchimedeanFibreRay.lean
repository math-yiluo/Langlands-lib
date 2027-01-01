import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAbsoluteRay

/-! # Identifying refined inversions with the signed lines over a wall -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive ClassicalTits ClassicalWeight LiftScalar
open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped _root_.Matrix Classical Pointwise

variable {n : ℕ} {κ : Kind} {L C : Levi κ n} {K : Type*} [RCLike K]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S P Q U : ParabolicPair R} (J : RootModel L S) (hL : L.Standard) (h : L.splitCenter = ⊤)
  {a : WeylLift P Q} {b : WeylLift P U} {A : ParabolicPair Q.zeroLevi}
  {f : WeylLift (Q.refinement A) S} (ha : a.rep = 1) (hf : f.rep = 1)

local notation "Ω" => positive κ n ∪ -positive κ n

namespace RootModel

variable (D : RootModel C P) (hC : C.Standard) (hs : SplitShape C P)

private theorem root_zero : D.readsRoots.root 0 = 0 := by
  have hn : (0 : Weight n) ∉ positiveWeights C := Finset.notMem_erase _ _
  simp [ReadsRoots.root, hn]

include hC in
private theorem root_eval_signed {α : Lattice n} (hα : α ∈ Ω) :
    ∃ s : ℝ, 0 < s ∧ ∀ y ∈ C.splitCenter,
      D.readsRoots.root (restrict C α) (D.matrices.eval y) = s * (dotProduct α y : ℤ) := by
  by_cases hz : restrict C α = 0
  · refine ⟨1, one_pos, fun y hy => ?_⟩
    rw [← restrict_eval _ _ hy, hz, D.root_zero]
    simp
  · obtain ⟨_, s, hp, he⟩ := D.readsRoots.root_spec hC (restrict_signed hα hz)
    exact ⟨s, hp, fun y hy => by rw [he _ hy, restrict_eval _ _ hy]⟩

include h ha hf in
private theorem eval_outer {y : Lattice n} (hy : y ∈ C.splitCenter) :
    f.split.symm (Q.refinementSplitEquiv A (0, a.split.symm (D.matrices.eval y))) =
      J.matrices.eval y := by
  apply Subtype.ext
  have hy' : y ∈ L.splitCenter := by rw [h]; trivial
  rw [f.split_symm_eq_ad, hf, R.ad_one, Q.coe_refinementSplitEquiv, Submodule.coe_zero,
    zero_add, a.split_symm_eq_ad, ha, R.ad_one, D.matrices.coe_eval hy, J.matrices.coe_eval hy']

include hL h ha hf hC hs in
/-- The projected direction agrees with the one read directly in the coarse
model, including for a line of the Levi, where both sides vanish. -/
theorem project_rayAt {α : Lattice n} (hα : α ∈ Ω) :
    a.projectDirection A (J.rayAt f α) = D.absoluteRay α := by
  obtain ⟨hr, r, hp, he⟩ := J.absoluteRoot hL h hα
  obtain ⟨s, hs', he'⟩ := D.root_eval_signed hC hα
  let β := f.split.symm.dualMap (J.readsRoots.root (restrict L α))
  have ht : a.split.symm.dualMap (Q.refinementOuterRoot A β) =
      (r / s) • D.readsRoots.root (restrict C α) := by
    apply LinearMap.ext_on_range (D.spans hs)
    intro y
    change J.readsRoots.root (restrict L α)
      (f.split.symm (Q.refinementSplitEquiv A (0, a.split.symm (D.matrices.eval y.val)))) =
        r / s * D.readsRoots.root (restrict C α) (D.matrices.eval y.val)
    rw [J.eval_outer h ha hf D y.property, he, he' _ y.property, ← mul_assoc,
      div_mul_cancel₀ _ hs'.ne']
  rw [J.rayAt_eq hL h f hα, a.projectDirection_ray A (f.isRoot_split hr)]
  change P.rootRay (a.split.symm.dualMap (Q.refinementOuterRoot A β)) = _
  rw [ht, P.rootRay_pos_smul (div_pos hp hs')]
  rfl

theorem support_of_ray {α : Lattice n} (hα : α ∈ Ω) (hne : D.absoluteRay α ≠ 0) :
    restrict C α ∈ positiveWeights C ∪ -positiveWeights C := by
  apply restrict_signed hα
  intro hz
  apply hne
  simp [absoluteRay, hz, D.root_zero, ParabolicPair.rootRay]

end RootModel

namespace PinnedPath

variable {E : Type*} [RCLike E] {C' C'' : Levi κ n} {p q : Signed n}
  {P' P'' : ParabolicPair R} {F : Frame κ n E G} {u : WeylLift P P'}
  {v : WeylLift P' P''} {w : WeylLift P P''} (Z : PinnedPath C C' C'' p q F u v w)
  (H : Paths C C' C'' p q) (e : ℝˣ) (hs : RootModel.SplitShape L S) (hd : RootModel.EvenEntries L R)
  {δ : Module.Dual ℝ P.splitPart} (hδ : δ ∈ a.positiveDirections)
  (hc : b.positiveDirections = RootArrangement.cross a.positiveDirections δ)

local notation "D" => Z.grading H e
local notation "Γ" => WeylLift.refinedDirections (a.ratio b) A

include hL h ha hf hs hd hδ hc in
theorem signedLines_bijOn : Set.BijOn (J.rayAt f) ↑((D).signedLines C δ) ↑(Γ) := by
  have hi := J.rayAt_bijOn hL h hs hd f
  have hiff {α : Lattice n} (hα : α ∈ Ω) :
      J.rayAt f α ∈ Γ ↔ restrict C α ∈ (D).weights.fibre δ := by
    rw [a.mem_refinedDirections_cross b A hδ hc, and_iff_right (hi.1 hα),
      J.project_rayAt hL h ha hf Z.root Z.hL Z.shape hα, Path.Rays.fibre, Finset.mem_filter]
    refine ⟨fun he => ⟨?_, he⟩, And.right⟩
    rw [Path.support, H.weights.first]
    apply Z.root.support_of_ray hα
    rw [he]
    intro hz
    have hp := hδ.2
    rw [hz, LinearMap.zero_apply] at hp
    exact lt_irrefl _ hp
  refine ⟨fun α hα => ?_, hi.2.1.mono (fun _ hα => (Finset.mem_filter.mp hα).1), ?_⟩
  · obtain ⟨hm, he⟩ := Finset.mem_filter.mp hα
    exact (hiff hm).mpr he
  · intro γ hγ
    obtain ⟨α, hm, rfl⟩ := hi.2.2 ((a.mem_refinedDirections_cross b A hδ hc).mp hγ).1
    exact ⟨α, Finset.mem_filter.mpr ⟨hm, (hiff hm).mp hγ⟩, rfl⟩

/-- Index a fine direction by its absolute line in the given coarse fibre. -/
def fibreLine (J : RootModel L S) (f : WeylLift (Q.refinement A) S)
    (δ : Module.Dual ℝ P.splitPart) (γ : Module.Dual ℝ (Q.refinement A).splitPart) : Lattice n :=
  Function.invFunOn (J.rayAt f) ↑((D).signedLines C δ) γ

include hL h ha hf hs hd hδ hc in
theorem fibreLine_spec : Set.BijOn (Z.fibreLine H e J f δ) ↑(Γ) ↑((D).signedLines C δ) ∧
    ∀ γ ∈ Γ, J.rayAt f (Z.fibreLine H e J f δ γ) = γ := by
  have hi := Z.signedLines_bijOn J hL h ha hf H e hs hd hδ hc
  exact ⟨hi.symm hi.invOn_invFunOn.symm, fun _ hγ => hi.invOn_invFunOn.2 hγ⟩

end PinnedPath
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
