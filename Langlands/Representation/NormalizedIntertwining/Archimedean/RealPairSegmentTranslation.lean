import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTensorProjection
import Langlands.Representation.RealReductive.Vogan.BlockRealMergedDegree

/-! # Translation on the real four-block flag -/
set_option autoImplicit false

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Automorphic.ComplexPlaceParameter

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open VoganThetaParabolic
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PairTranslation
open private exteriorOccurrences from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationEndpoints
open private refinedPairedGrade_rev from Langlands.Representation.RealReductive.Vogan.BlockRealMergedDegree

variable {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
local notation "N" => 2 * (r + s)
local notation "e" => refinedPairedGrade r s
local notation "σ" => (Fin.revPerm : Equiv.Perm (Fin N))
local notation "hσ" => (@Fin.rev_involutive N)
local notation "he" => refinedPairedGrade_rev r s

/-- The coordinate blocks in decreasing order of grade. -/
abbrev shape : BlockShape N where
  length := 4
  size := ![r,s,s,r]
  positive := by intro i; fin_cases i <;> first | exact hr | exact hs
  sum_eq := by simp [Fin.sum_univ_succ]; omega

local notation "B" => shape hr hs

private theorem pos0 (i : Fin r) : ((B).index 0 i).val = i.val := by
  change (finSigmaFinEquiv (n := (B).size) ⟨0,i⟩).val = _
  rw [finSigmaFinEquiv_apply]
  change (∑ j : Fin 0, (B).size (Fin.castLE (by decide : 0 ≤ 4) j)) + i.val = _
  simp
private theorem pos1 (i : Fin s) : ((B).index 1 i).val = r + i.val := by
  change (finSigmaFinEquiv (n := (B).size) ⟨1,i⟩).val = _
  rw [finSigmaFinEquiv_apply]
  change (∑ j : Fin 1, (B).size (Fin.castLE (by decide : 1 ≤ 4) j)) + i.val = _
  rw [Fin.sum_univ_one]; rfl
private theorem pos2 (i : Fin s) : ((B).index 2 i).val = r + s + i.val := by
  change (finSigmaFinEquiv (n := (B).size) ⟨2,i⟩).val = _
  rw [finSigmaFinEquiv_apply]
  change (∑ j : Fin 2, (B).size (Fin.castLE (by decide : 2 ≤ 4) j)) + i.val = _
  rw [Fin.sum_univ_two]; rfl
private theorem pos3 (i : Fin r) : ((B).index 3 i).val = r + s + s + i.val := by
  change (finSigmaFinEquiv (n := (B).size) ⟨3,i⟩).val = _
  rw [finSigmaFinEquiv_apply]
  change (∑ j : Fin 3, (B).size (Fin.castLE (by decide : 3 ≤ 4) j)) + i.val = _
  rw [Fin.sum_univ_three]; rfl

private theorem grade (i : Fin N) : e i = ![(2 : ℤ),1,-1,-2] (blockIndex B i) := by
  obtain ⟨⟨a,j⟩, rfl⟩ := (B).indexEquiv.surjective i
  change e ((B).index a j) = ![(2 : ℤ),1,-1,-2] (blockIndex B ((B).index a j))
  rw [blockIndex_index]
  fin_cases a
  · change e ((B).index 0 j) = 2
    have hj : j.val < r := j.isLt
    erw [refinedPairedGrade, pos0 hr hs j]; split_ifs <;> omega
  · change e ((B).index 1 j) = 1
    have hj : j.val < s := j.isLt
    erw [refinedPairedGrade, pos1 hr hs j]; split_ifs <;> omega
  · change e ((B).index 2 j) = -1
    have hj : j.val < s := j.isLt
    erw [refinedPairedGrade, pos2 hr hs j]; split_ifs <;> omega
  · change e ((B).index 3 j) = -2
    erw [refinedPairedGrade, pos3 hr hs j]; split_ifs <;> omega

/-- Each string starts at the last coordinate of its block. -/
def strings : RealSegmentStringIndex r s ≃ (Fin N ⊕ Fin 0) := by
  let f : RealSegmentStringIndex r s → Fin N ⊕ Fin 0 := Sum.elim
    (fun i => Sum.inl ((B).index 3 i.rev)) (Sum.elim (fun i => Sum.inl ((B).index 2 i.rev))
    (Sum.elim (fun i => Sum.inl ((B).index 1 i.rev)) (fun i => Sum.inl ((B).index 0 i.rev))))
  refine Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨?_, ?_⟩)
  · rintro (i | j)
    · obtain ⟨⟨a,j⟩, rfl⟩ := (B).indexEquiv.surjective i
      change ∃ x, f x = Sum.inl ((B).index a j)
      fin_cases a
      · refine ⟨.inr (.inr (.inr j.rev)), ?_⟩; simp [f]; exact congrArg _ (Fin.rev_rev j)
      · refine ⟨.inr (.inr (.inl j.rev)), ?_⟩; simp [f]; exact congrArg _ (Fin.rev_rev j)
      · refine ⟨.inr (.inl j.rev), ?_⟩; simp [f]; exact congrArg _ (Fin.rev_rev j)
      · refine ⟨.inl j.rev, ?_⟩; simp [f]; exact congrArg _ (Fin.rev_rev j)
    · exact Fin.elim0 j
  · simp [RealSegmentStringIndex]; omega

variable (both : Bool)
/-- The exterior degree, including the inner block when both pairs shift. -/
abbrev degree (r s : ℕ) (both : Bool) := if both then r+s else r
local notation "p" => degree r s both

def first : TranslationSubset N p :=
  ⟨Finset.univ.map (Fin.castLEEmb (by clear hr hs; unfold degree; split <;> omega : p ≤ N)),
    by change (Finset.univ.map _).card = p; simp⟩

def last : TranslationSubset N p :=
  ⟨(first (r := r) (s := s) both).val.map (σ).toEmbedding, by
    change (Finset.map _ _).card = p
    rw [Finset.card_map]; exact (first (r := r) (s := s) both).property⟩
local notation "S" => first (r := r) (s := s) both
local notation "T" => last (r := r) (s := s) both

private theorem mem_first (i : Fin N) : i ∈ (S).val ↔ i.val < p := by
  rw [first, Finset.mem_map]
  constructor
  · rintro ⟨j, _, rfl⟩; exact j.isLt
  · exact fun h => ⟨⟨i.val, h⟩, Finset.mem_univ _, rfl⟩

private theorem mem_last (i : Fin N) : i ∈ (T).val ↔ i.rev.val < p := by
  rw [last, Finset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    change j.rev.rev.val < p
    rw [Fin.rev_rev]; exact (mem_first both j).mp hj
  · intro h
    exact ⟨i.rev, (mem_first both _).mpr h, Fin.rev_rev i⟩

theorem disjoint : Disjoint (S).val (T).val := by
  rw [Finset.disjoint_left]
  intro i hi hj
  rw [mem_first, degree] at hi
  rw [mem_last, Fin.val_rev, degree] at hj
  split at hi <;> split at hj <;> omega

private theorem cut (i : Fin N) (hi : i ∈ (S).val) (j : Fin N) (hj : j ∉ (S).val) : e j < e i := by
  rw [mem_first, degree] at hi hj
  unfold refinedPairedGrade
  split_ifs at * <;> omega

private theorem cut' (i : Fin N) (hi : i ∈ (T).val) (j : Fin N) (hj : j ∉ (T).val) : e i < e j := by
  have h := cut both i.rev ((mem_first both _).mpr ((mem_last both _).mp hi)) j.rev
    (fun h => hj ((mem_last both _).mpr ((mem_first both _).mp h)))
  rwa [he, he, neg_lt_neg_iff] at h

theorem grade_order (i j : Fin N) (h : e j ≤ e i) :
    translationExtremalGrade S T j ≤ translationExtremalGrade S T i := by
  have h₁ : j ∈ (S).val → i ∈ (S).val := fun hj => by
    by_contra hi
    exact (not_lt.mpr h) (cut both j hj i hi)
  have h₂ : i ∈ (T).val → j ∈ (T).val := fun hi => by
    by_contra hj
    exact (not_lt.mpr h) (cut' both i hi j hj)
  unfold translationExtremalGrade
  split_ifs <;> first | decide | tauto

variable (m : ℕ) (b b' t u : ℝ) (c : Fin 4 → ℂ)
local notation "a'" => (ite (both = true) (m : ℝ) 0)
local notation "v₀" => (fun _ : Fin m => (S, T))
local notation "E" => strings hr hs

private theorem coordinate (i : Fin N) : translationIndexWeight v₀ i =
    (if i.val < p then (m : ℝ) else 0) - (if i.rev.val < p then (m : ℝ) else 0) := by
  simp only [translationIndexWeight, exteriorTranslationWeight, exteriorOccurrences,
    mem_first, mem_last]
  split_ifs <;> simp_all

private theorem weight : realSegmentStringWeight E v₀ = realSegmentFourCorrections r s m a' := by
  funext x
  rcases x with (i | j | j | i)
  · change translationIndexWeight v₀ ((B).index 3 i.rev) = -(m : ℝ)
    rw [coordinate, Fin.val_rev, pos3 hr hs i.rev, degree]
    split_ifs <;> first | omega | simp
  · change translationIndexWeight v₀ ((B).index 2 j.rev) = -a'
    rw [coordinate, Fin.val_rev, pos2 hr hs j.rev, degree]
    split_ifs <;> first | omega | simp
  · change translationIndexWeight v₀ ((B).index 1 j.rev) = a'
    rw [coordinate, Fin.val_rev, pos1 hr hs j.rev, degree]
    split_ifs <;> first | omega | simp
  · change translationIndexWeight v₀ ((B).index 0 i.rev) = (m : ℝ)
    rw [coordinate, Fin.val_rev, pos0 hr hs i.rev, degree]
    split_ifs <;> first | omega | simp

private theorem base (h₀ : (c 0).re = b-t-m+s+1/2) (h₁ : (c 1).re = b'-u-a'+1/2)
    (h₂ : (c 2).re = b'+u+a'-s+1/2) (h₃ : (c 3).re = b+t+m-r-s+1/2) :
    realSegmentStringBase B c E Fin.elim0 =
      realSegmentFourStrings r s (b+t+m) (b'+u+a') (b'-u-a') (b-t-m) := by
  funext x
  rcases x with (i | j | j | i)
  · change (c (blockIndex B ((B).index 3 i.rev)) - rho N ((B).index 3 i.rev)).re = b+t+m-i.val
    rw [blockIndex_index B 3 i.rev, Complex.sub_re, h₃, rho, pos3 hr hs i.rev]
    simp; ring
  · change (c (blockIndex B ((B).index 2 j.rev)) - rho N ((B).index 2 j.rev)).re = b'+u+a'-j.val
    rw [blockIndex_index B 2 j.rev, Complex.sub_re, h₂, rho, pos2 hr hs j.rev]
    simp; ring
  · change (c (blockIndex B ((B).index 1 j.rev)) - rho N ((B).index 1 j.rev)).re = b'-u-a'-j.val
    rw [blockIndex_index B 1 j.rev, Complex.sub_re, h₁, rho, pos1 hr hs j.rev]
    simp; ring
  · change (c (blockIndex B ((B).index 0 i.rev)) - rho N ((B).index 0 i.rev)).re = b-t-m-i.val
    rw [blockIndex_index B 0 i.rev, Complex.sub_re, h₀, rho, pos0 hr hs i.rev]
    simp; ring

set_option maxHeartbeats 1600000
variable (Q : VoganThetaParabolic (glReal (2 * (r + s))))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix Fin.revPerm Fin.rev_involutive X).BlockTriangular
    (OrderDual.toDual ∘ refinedPairedGrade r s))
  (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ)
local notation "d" => realSegmentTranslationParabolicDiagonal e σ hσ Q hQ

private theorem pairData (hu : 0 ≤ u) (hut : u ≤ t) (hb : |b-b'| ≤ t-u)
    (h₀ : (c 0).re = b-t-m+s+1/2) (h₁ : (c 1).re = b'-u-a'+1/2)
    (h₂ : (c 2).re = b'+u+a'-s+1/2) (h₃ : (c 3).re = b+t+m-r-s+1/2)
    (hProj : ∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
      blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val))
    (hα : ∀ i, α (Q.projection (d (Pi.single i 1))) = c (blockIndex B i)) :
    RealSegmentTranslationData (m := m) B E e σ hσ Q hQ α c S T Fin.elim0 b b' t u a' := by
  refine ⟨he, hProj, ?_, ?_, hα, cut both, cut' both, hr, hs, hu, hut, hb, ?_, ?_,
    base hr hs both m b b' t u c h₀ h₁ h₂ h₃, weight hr hs both m, ?_, ?_, ?_⟩
  · intro i j
    rw [grade hr hs, grade hr hs]
    exact (by decide : ∀ a l : Fin 4, ![(2 : ℤ),1,-1,-2] a = ![(2 : ℤ),1,-1,-2] l ↔ a = l) _ _
  · intro i j
    rw [grade hr hs, grade hr hs]
    exact (by decide : ∀ a l : Fin 4, a < l → ![(2 : ℤ),1,-1,-2] l < ![(2 : ℤ),1,-1,-2] a) _ _
  · split <;> simp
  · cases both <;> simp [degree, add_mul, mul_comm]
  · intro i j hij
    exact Or.inl ⟨3, i.rev, j.rev, Fin.rev_le_rev.mpr hij, rfl, rfl⟩
  · intro i j hij
    exact Or.inl ⟨2, i.rev, j.rev, Fin.rev_le_rev.mpr hij, rfl, rfl⟩
  · intro i j hij
    exact Or.inl ⟨1, i.rev, j.rev, Fin.rev_le_rev.mpr hij, rfl, rfl⟩

local notation "C" => realSegmentExtremalCoefficient (m := m) σ hσ e he Q hQ S T
  (disjoint both) (grade_order both)
local notation "F" => realTranslationTensorPair N p m σ hσ
local notation "χ" => realPairedNormalizedCharacter σ hσ (realSegmentTranslationParameter B c v₀)

variable (D : ModuleRep.{0,0,0} Q.parabolicPair) (j : ℕ)
  (H X : ModuleRep.{0,0,0} (glReal (2 * (r + s))).harishChandraPair)

/-- Translation on the flag with grades `2,1,-1,-2`, shifting the outer pair
and optionally the inner pair by the same amount. -/
def RealPairSegmentTranslationStatement : Prop :=
  0 ≤ u → u ≤ t → |b-b'| ≤ t-u →
  (c 0).re = b-t-m+s+1/2 → (c 1).re = b'-u-a'+1/2 →
  (c 2).re = b'+u+a'-s+1/2 → (c 3).re = b+t+m-r-s+1/2 →
  (∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val)) →
  (∀ i, α (Q.projection (d (Pi.single i 1))) = c (blockIndex B i)) →
  Nonempty (D.Space ≃ₗ[ℂ] ℂ) → (∀ A x, D.lieAction A x = α (Q.projection A) • x) →
  IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j D X →
  IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j
    (D.tensorProduct C (fun _ _ h => Q.intermediateTangent_one h)) H →
  RealSegmentCentralProjection χ H
    (X.tensorProduct F (fun _ _ h => (show (glReal N).IsPairTangent _ _ from h).1))

theorem realPairSegmentTranslation :
    RealPairSegmentTranslationStatement hr hs both m b b' t u c Q hQ α D j H X := by
  intro hu hut hb h₀ h₁ h₂ h₃ hProj hα hl hD hX hH
  have hd := pairData hr hs both m b b' t u c Q hQ α hu hut hb h₀ h₁ h₂ h₃ hProj hα
  exact realSegmentTensorProjection_extremal B E e σ hσ Q hQ α c S T Fin.elim0
    b b' t u a' D j H X he (disjoint both) (grade_order both) hd hl hD hX hH

#check RealPairSegmentTranslationStatement

end PairTranslation
end Langlands.NormalizedIntertwining.Archimedean
