import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPinnedPath

/-! # The cocharacter vector on a graded spectral axis -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical.PinnedPath

open Langlands.RealReductive ClassicalTits ClassicalWeight LiftScalar ArchimedeanFactors
open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped _root_.Matrix Classical

variable {n : ℕ} {κ : Kind} {K E : Type*} [RCLike K] [RCLike E]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S U V : ParabolicPair R} {L M N : Levi κ n} {p q : Signed n} {F : Frame κ n E G}
  {a : WeylLift S U} {b : WeylLift U V} {w : WeylLift S V}
  (Z : PinnedPath L M N p q F a b w) (H : Paths L M N p q) (e : ℝˣ)
  (B : Weight n → WallBlock) (i : CompactLabel S)

local notation "D" => Z.grading H e
local notation "Ξ" => RelativeGrading.spectrum D B

/-- Spectral axis at the chosen label, in the scale of the cocharacter. -/
def scaledAxis (β : Weight n) : i.pair.splitPart :=
  (e.val * (((D).degree β).val : ℝ)) • (Ξ).axisAt i ((D).weights.dir β)

/-- Any supported cocharacter in the split centre gives its own vector
after scaling the spectral axis by the grading degree and field factor. -/
theorem coroot_axis {x : Lattice n} (hx : x ∈ L.splitCenter)
    (hs : restrict L x ∈ H.P.support) :
    (e.val * (((D).degree (restrict L x)).val : ℝ)) •
      (Ξ).axisAt i ((D).weights.dir (restrict L x)) =
        i.lift.split.symm (Z.root.matrices.eval x) := by
  apply i.lift.split.injective
  rw [map_smul, LinearEquiv.apply_symm_apply]
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro f
  rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  let ν := ParabolicPair.ComplexDual.ofReal S f
  exact (congrArg ((e.val : ℂ) * ·) (Z.axis H e B ν i hs)).trans
    ((Z.root.spans Z.shape).shift_eval e ν ⟨x, hx⟩)

theorem scaledAxis_eq {x : Lattice n} (hx : x ∈ L.splitCenter)
    (hs : restrict L x ∈ H.P.support) :
    Z.scaledAxis H e B i (restrict L x) = i.lift.split.symm (Z.root.matrices.eval x) :=
  Z.coroot_axis H e B i hx hs

/-- A signed representative of a positive label on a ray has the same
degree in either orientation. -/
theorem signed_direction {α : Lattice n} (hβ : restrict L α ∈ H.P.P₁)
    {δ : Module.Dual ℝ S.splitPart}
    (hd : (D).weights.dir (restrict L α) = δ ∨ -(D).weights.dir (restrict L α) = δ) :
    ∃ x : Lattice n, (x = α ∨ x = -α) ∧ restrict L x ∈ H.P.support ∧
      (D).weights.dir (restrict L x) = δ ∧ (D).degree (restrict L x) = (D).degree (restrict L α) := by
  have hs : restrict L α ∈ H.P.support := Finset.mem_union_left _ hβ
  rcases hd with h | h
  · exact ⟨α, Or.inl rfl, hs, h, rfl⟩
  refine ⟨-α, Or.inr rfl, ?_⟩
  rw [map_neg, (D).weights.neg _ hs]
  refine ⟨H.P.neg_support hs, h, ?_⟩
  change levelDegree L (-(restrict L α)) = levelDegree L (restrict L α)
  apply Subtype.ext
  simp [levelDegree]

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical.PinnedPath
