import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCorootAxis
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergConjugation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergFibre
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergCharacter

/-! # Matching both short unitary directions to the matrix realization -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical.PinnedPath

open Langlands.RealReductive ClassicalTits ClassicalWeight ClassicalAdjoint LiftScalar
open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open ArchimedeanFactors SmoothModel.Wall.Heisenberg
open scoped Classical Pointwise _root_.Matrix

universe v d

variable {n : ℕ} {L M N : Levi .linear n} {K E : Type*} [RCLike K] [RCLike E]
  [IsModuleTopology ℝ (Matrix (Coord .linear n) (Coord .linear n) K)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord .linear n) (Coord .linear n) K) G}
  {S U V : ParabolicPair R} {p q : Signed n} {F : ClassicalTits.Frame .linear n E G}
  {a : WeylLift S U} {b : WeylLift U V} {w : WeylLift S V}
  (Z : PinnedPath L M N p q F a b w) (H : Paths L M N p q)
  (ht : Twist.unitary.Fits L) (hl : Function.Injective L.level)
  {i j : Fin n} (hij : i < j) (hj : j.rev = j)
  (φ : ClassicalAdjoint.Parameter L .unitary component) (hφ : φ.Bounded)

local notation "β" => restrict L (ClassicalTits.axis i)
local notation "D" => Z.grading H 1
local notation "Ξ" => fineSpectrum D ht φ hφ
local notation "α" => Z.unitaryAxisRay i

/-- Differential of the opposite endpoint cocharacter in the given chamber. -/
def unitarySplit (l : CompactLabel S) (i : Fin n) : l.pair.splitPart :=
  l.lift.split.symm (Z.root.matrices.eval (ClassicalTits.axis i - ClassicalTits.axis i.rev))

include hl hij hj in
theorem unitary_split_axis (l : CompactLabel S) :
    (2 * ((levelDegree L β).val : ℝ)) • (Ξ).axisAt l α = Z.unitarySplit l i ∧
    (2 * ((levelDegree L β).val : ℝ)) • (Ξ).axisAt l (-α) = -Z.unitarySplit l i := by
  obtain ⟨hβ,h₂⟩ := positive_chain ht hl hij hj
  have h₁ : β ∈ H.P.P₁ := H.weights.first.symm ▸ hβ
  have hp : α ∈ (labeling S).pos (baseLabel S) :=
    ((D).weights.start β (Finset.mem_union_left _ h₁)).mp h₁
  have hr := ((labeling S).chamber (baseLabel S)).subset hp
  have hdir : (D).weights.dir (β + β) = α :=
    double_direction Z.root.readsRoots Z.hL (Z.root.regular Z.hL) (Z.root.spans Z.shape) hβ h₂
  let y := ClassicalTits.axis i - ClassicalTits.axis i.rev
  have hy : restrict L y = β + β := by
    unfold y
    rw [map_sub, show restrict L (ClassicalTits.axis i.rev) = -β from reversed_axis ht i,
      sub_neg_eq_add]
  have hs : restrict L y ∈ H.P.support := by
    rw [hy]
    exact Finset.mem_union_left _ (H.weights.first.symm ▸ h₂)
  let B := fun γ => WallBlock.real 1 1 one_pos
    (blocks ht φ.unitaryAngular (φ.unitaryAngular_bounded hφ) γ)
  have hax := Z.coroot_axis H 1 B l (test_mem ht hl i) hs
  change ((1 : ℝˣ).val * ((levelDegree L (restrict L y)).val : ℝ)) •
    (Ξ).axisAt l ((D).weights.dir (restrict L y)) = Z.unitarySplit l i at hax
  rw [hy, hdir, level_double Z.hL hβ, Units.val_one, one_mul] at hax
  change ((↑(2 * (levelDegree L β).val : ℕ) : ℝ) • _ : l.pair.splitPart) = _ at hax
  rw [Nat.cast_mul, Nat.cast_ofNat] at hax
  refine ⟨hax, ?_⟩
  rw [RootSpectrum.axisAt, RootSpectrum.axis_neg _ _ hr, map_neg, smul_neg, ← hax]
  rfl

variable {l r : CompactLabel S} {B : RootBases S}
  {σ : HilbertRepresentation.{v,d} l.pair.zeroLeviSubgroup}

/-- A realization at the signed cocharacter supplies the multipliable case of the
mixed root criterion in either orientation. Its phase weight is always read at `i`. -/
theorem unitary_mixed {δ : Module.Dual ℝ S.splitPart} {J : l.pair.splitPart}
    (hs : (δ = α ∧ J = Z.unitarySplit l i) ∨ (δ = -α ∧ J = -Z.unitarySplit l i))
    (c : Realization (l.lift.ratio r.lift) B l.lift r.lift σ J
      ((diagonalChain ht hl (below_reverse hij hj).ne hj).planeCharacter φ.unitaryAngular).weight) :
    Wall.MixedRootWithHeisenberg (l.lift.ratio r.lift) B l.lift r.lift σ
      ((Ξ).blocks δ) ((Ξ).axisAt l δ) := by
  let t := diagonalChain ht hl (below_reverse hij hj).ne hj
  let m := (t.planeCharacter φ.unitaryAngular).weight
  let ε := (t.central ht φ.unitaryAngular (φ.unitaryAngular_bounded hφ)).parity
  have he : Even (m + 1 - (ε.val : ℤ)) :=
    t.central_even ht φ.unitaryAngular (φ.unitaryAngular_bounded hφ)
  obtain ⟨hp,hn⟩ := Z.unitary_axis_blocks H 1 ht hl hij hj φ hφ
  obtain ⟨ha,hb⟩ := Z.unitary_split_axis H ht hl hij hj φ hφ l
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [← ha] at c
    exact mixed (Realization.rootData (levelDegree L β) ε he hp c)
  · have he' : Even (-m + 1 - (ε.val : ℤ)) := by
      obtain ⟨k,hk⟩ := he
      exact ⟨k - m, by omega⟩
    rw [← hb] at c
    exact mixed (Realization.rootData (levelDegree L β) ε he' hn c.reflected)

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical.PinnedPath
