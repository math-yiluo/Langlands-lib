import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTensorProjection

/-! # Translation on the real three-block flag -/
set_option autoImplicit false

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Automorphic.ComplexPlaceParameter

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open VoganThetaParabolic
attribute [local instance 100] LieRing.ofAssociativeRing

namespace MixedTranslation
open private exteriorOccurrences from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationEndpoints

variable {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
local notation "N" => r + s + r
local notation "σ" => (Fin.revPerm : Equiv.Perm (Fin N))
local notation "hσ" => (@Fin.rev_involutive N)

/-- The middle real block has grade zero. -/
def mixedGrade (r s : ℕ) (i : Fin (r+s+r)) : ℤ :=
  if i.val < r then 1 else if i.val < r+s then 0 else -1
local notation "e" => mixedGrade r s

theorem reversed (r s : ℕ) (i : Fin (r+s+r)) : mixedGrade r s i.rev = -mixedGrade r s i := by
  simp only [mixedGrade, Fin.val_rev]
  split_ifs <;> omega
local notation "he" => reversed r s

/-- The outer conjugate blocks surround the real block. -/
abbrev shape : BlockShape N where
  length := 3
  size := ![r,s,r]
  positive := by intro i; fin_cases i <;> first | exact hr | exact hs
  sum_eq := by simp [Fin.sum_univ_succ, add_assoc]

local notation "B" => shape hr hs
private theorem pos0 (i : Fin r) : ((B).index 0 i).val = i.val := by
  change (finSigmaFinEquiv (n := (B).size) ⟨0,i⟩).val = _
  rw [finSigmaFinEquiv_apply]
  change (∑ j : Fin 0, (B).size (Fin.castLE (by decide : 0 ≤ 3) j)) + i.val = _
  simp
private theorem pos1 (i : Fin s) : ((B).index 1 i).val = r + i.val := by
  change (finSigmaFinEquiv (n := (B).size) ⟨1,i⟩).val = _
  rw [finSigmaFinEquiv_apply]
  change (∑ j : Fin 1, (B).size (Fin.castLE (by decide : 1 ≤ 3) j)) + i.val = _
  rw [Fin.sum_univ_one]; rfl
private theorem pos2 (i : Fin r) : ((B).index 2 i).val = r + s + i.val := by
  change (finSigmaFinEquiv (n := (B).size) ⟨2,i⟩).val = _
  rw [finSigmaFinEquiv_apply]
  change (∑ j : Fin 2, (B).size (Fin.castLE (by decide : 2 ≤ 3) j)) + i.val = _
  rw [Fin.sum_univ_two]; rfl

private theorem grade (i : Fin N) : e i = ![(1 : ℤ),0,-1] (blockIndex B i) := by
  obtain ⟨⟨a,j⟩, rfl⟩ := (B).indexEquiv.surjective i
  change e ((B).index a j) = ![(1 : ℤ),0,-1] (blockIndex B ((B).index a j))
  rw [blockIndex_index]
  fin_cases a
  · change e ((B).index 0 j) = 1
    have hj : j.val < r := j.isLt
    erw [mixedGrade, pos0 hr hs j]; split_ifs <;> omega
  · change e ((B).index 1 j) = 0
    have hj : j.val < s := j.isLt
    erw [mixedGrade, pos1 hr hs j]; split_ifs <;> omega
  · change e ((B).index 2 j) = -1
    erw [mixedGrade, pos2 hr hs j]; split_ifs <;> omega

/-- Read the three blocks backwards and insert a copy of the middle string. -/
def strings : RealSegmentStringIndex r s ≃ (Fin N ⊕ Fin s) := by
  let f : RealSegmentStringIndex r s → Fin N ⊕ Fin s := Sum.elim
    (fun i => Sum.inl ((B).index 2 i.rev)) (Sum.elim (fun i => Sum.inl ((B).index 1 i.rev))
    (Sum.elim Sum.inr (fun i => Sum.inl ((B).index 0 i.rev))))
  refine Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨?_, ?_⟩)
  · rintro (i | j)
    · obtain ⟨⟨a,j⟩, rfl⟩ := (B).indexEquiv.surjective i
      change ∃ x, f x = Sum.inl ((B).index a j)
      fin_cases a
      · refine ⟨.inr (.inr (.inr j.rev)), ?_⟩; simp [f]; exact congrArg _ (Fin.rev_rev j)
      · refine ⟨.inr (.inl j.rev), ?_⟩; simp [f]; exact congrArg _ (Fin.rev_rev j)
      · refine ⟨.inl j.rev, ?_⟩; simp [f]; exact congrArg _ (Fin.rev_rev j)
    · exact ⟨.inr (.inr (.inl j)), rfl⟩
  · simp [RealSegmentStringIndex]; omega

local notation "E" => strings hr hs

def first : TranslationSubset N r :=
  ⟨Finset.univ.map (Fin.castLEEmb (Nat.le_add_left r (r+s))),
    by change (Finset.univ.map _).card = r; simp⟩
local notation "S" => first (r := r) (s := s)

def last : TranslationSubset N r :=
  ⟨(S).val.map (σ).toEmbedding, by
    change (Finset.map _ _).card = r
    rw [Finset.card_map]; exact (S).property⟩
local notation "T" => last (r := r) (s := s)
private theorem mem_first (i : Fin N) : i ∈ (S).val ↔ i.val < r := by
  rw [first, Finset.mem_map]
  constructor
  · rintro ⟨j, _, rfl⟩; exact j.isLt
  · exact fun h => ⟨⟨i.val, h⟩, Finset.mem_univ _, rfl⟩

private theorem mem_last (i : Fin N) : i ∈ (T).val ↔ i.rev.val < r := by
  rw [last, Finset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    change j.rev.rev.val < r
    rw [Fin.rev_rev]; exact (mem_first j).mp hj
  · intro h
    exact ⟨i.rev, (mem_first i.rev).mpr h, Fin.rev_rev i⟩

theorem disjoint : Disjoint (S).val (T).val := by
  rw [Finset.disjoint_left]
  intro i hi hj
  rw [mem_first] at hi
  rw [mem_last, Fin.val_rev] at hj
  omega

private theorem cut (i : Fin N) (hi : i ∈ (S).val) (j : Fin N) (hj : j ∉ (S).val) : e j < e i := by
  rw [mem_first] at hi hj
  unfold mixedGrade
  split_ifs <;> omega

private theorem cut' (i : Fin N) (hi : i ∈ (T).val) (j : Fin N) (hj : j ∉ (T).val) : e i < e j := by
  have h := cut i.rev ((mem_first i.rev).mpr ((mem_last i).mp hi)) j.rev
    (fun h => hj ((mem_last j).mpr ((mem_first j.rev).mp h)))
  rwa [he, he, neg_lt_neg_iff] at h

private theorem grade_eq (i : Fin N) : translationExtremalGrade S T i = e i := by
  simp only [translationExtremalGrade, mem_first, mem_last, Fin.val_rev, mixedGrade]
  split_ifs <;> omega

theorem grade_order (i j : Fin N) (h : e j ≤ e i) :
    translationExtremalGrade S T j ≤ translationExtremalGrade S T i := by
  rwa [grade_eq, grade_eq]

variable (m : ℕ) (b b' t : ℝ) (c : Fin 3 → ℂ)
local notation "v₀" => (fun _ : Fin m => (S, T))
local notation "pad" => (fun j : Fin s => b' - Fin.val j)

private theorem coordinate (i : Fin N) : translationIndexWeight v₀ i =
    (if i.val < r then (m : ℝ) else 0) - (if i.rev.val < r then (m : ℝ) else 0) := by
  simp only [translationIndexWeight, exteriorTranslationWeight, exteriorOccurrences,
    mem_first, mem_last]
  split_ifs <;> simp_all

private theorem weight : realSegmentStringWeight E v₀ = realSegmentFourCorrections r s m 0 := by
  funext x
  rcases x with (i | j | j | i)
  · change translationIndexWeight v₀ ((B).index 2 i.rev) = -(m : ℝ)
    rw [coordinate, Fin.val_rev, pos2 hr hs i.rev]
    split_ifs <;> first | omega | simp
  · change translationIndexWeight v₀ ((B).index 1 j.rev) = -(0 : ℝ)
    rw [coordinate, Fin.val_rev, pos1 hr hs j.rev]
    split_ifs <;> first | omega | simp
  · rfl
  · change translationIndexWeight v₀ ((B).index 0 i.rev) = (m : ℝ)
    rw [coordinate, Fin.val_rev, pos0 hr hs i.rev]
    split_ifs <;> first | omega | simp

private theorem base (h₀ : (c 0).re = b-t-m+s/2+1/2) (h₁ : (c 1).re = b'-s/2+1/2)
    (h₂ : (c 2).re = b+t+m-r-s/2+1/2) :
    realSegmentStringBase B c E pad =
      realSegmentFourStrings r s (b+t+m) (b'+0+0) (b'-0-0) (b-t-m) := by
  funext x
  rcases x with (i | j | j | i)
  · change (c (blockIndex B ((B).index 2 i.rev)) - rho N ((B).index 2 i.rev)).re = b+t+m-i.val
    rw [blockIndex_index B 2 i.rev, Complex.sub_re, h₂, rho, pos2 hr hs i.rev]
    simp; ring
  · change (c (blockIndex B ((B).index 1 j.rev)) - rho N ((B).index 1 j.rev)).re = b'+0+0-j.val
    rw [blockIndex_index B 1 j.rev, Complex.sub_re, h₁, rho, pos1 hr hs j.rev]
    simp; ring
  · change b' - j.val = b'-0-0-j.val
    simp
  · change (c (blockIndex B ((B).index 0 i.rev)) - rho N ((B).index 0 i.rev)).re = b-t-m-i.val
    rw [blockIndex_index B 0 i.rev, Complex.sub_re, h₀, rho, pos0 hr hs i.rev]
    simp; ring

set_option maxHeartbeats 1600000
variable (Q : VoganThetaParabolic (glReal (r+s+r)))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix Fin.revPerm Fin.rev_involutive X).BlockTriangular
    (OrderDual.toDual ∘ mixedGrade r s))
  (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ)
local notation "d" => realSegmentTranslationParabolicDiagonal e σ hσ Q hQ

private theorem mixedData (hb : |b-b'| ≤ t) (h₀ : (c 0).re = b-t-m+s/2+1/2)
    (h₁ : (c 1).re = b'-s/2+1/2) (h₂ : (c 2).re = b+t+m-r-s/2+1/2)
    (hProj : ∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
      blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val))
    (hα : ∀ i, α (Q.projection (d (Pi.single i 1))) = c (blockIndex B i)) :
    RealSegmentTranslationData (m := m) B E e σ hσ Q hQ α c S T pad b b' t 0 0 := by
  refine ⟨he, hProj, ?_, ?_, hα, cut, cut', hr, hs, le_rfl, (abs_nonneg _).trans hb,
    by simpa using hb, Or.inl rfl, by simp [mul_comm],
    base hr hs m b b' t c h₀ h₁ h₂, weight hr hs m, ?_, ?_, ?_⟩
  · intro i j
    rw [grade hr hs, grade hr hs]
    exact (by decide : ∀ a l : Fin 3, ![(1 : ℤ),0,-1] a = ![(1 : ℤ),0,-1] l ↔ a = l) _ _
  · intro i j
    rw [grade hr hs, grade hr hs]
    exact (by decide : ∀ a l : Fin 3, a < l → ![(1 : ℤ),0,-1] l < ![(1 : ℤ),0,-1] a) _ _
  · intro i j hij
    exact Or.inl ⟨2, i.rev, j.rev, Fin.rev_le_rev.mpr hij, rfl, rfl⟩
  · intro i j hij
    exact Or.inl ⟨1, i.rev, j.rev, Fin.rev_le_rev.mpr hij, rfl, rfl⟩
  · intro i j _
    exact Or.inr ⟨i, j, rfl, rfl⟩

local notation "C" => realSegmentExtremalCoefficient (m := m) σ hσ e he Q hQ S T disjoint grade_order
local notation "F" => realTranslationTensorPair N r m σ hσ
local notation "χ" => realPairedNormalizedCharacter σ hσ (realSegmentTranslationParameter B c v₀)

variable (D : ModuleRep.{0,0,0} Q.parabolicPair) (j : ℕ)
  (H X : ModuleRep.{0,0,0} (glReal (r+s+r)).harishChandraPair)

/-- Translation with one conjugate pair and one unshifted real block. -/
def RealMixedSegmentTranslationStatement : Prop :=
  |b-b'| ≤ t → (c 0).re = b-t-m+s/2+1/2 → (c 1).re = b'-s/2+1/2 →
  (c 2).re = b+t+m-r-s/2+1/2 →
  (∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val)) →
  (∀ i, α (Q.projection (d (Pi.single i 1))) = c (blockIndex B i)) →
  Nonempty (D.Space ≃ₗ[ℂ] ℂ) → (∀ A x, D.lieAction A x = α (Q.projection A) • x) →
  IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j D X →
  IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j
    (D.tensorProduct C (fun _ _ h => Q.intermediateTangent_one h)) H →
  RealSegmentCentralProjection χ H
    (X.tensorProduct F (fun _ _ h => (show (glReal N).IsPairTangent _ _ from h).1))

theorem realMixedSegmentTranslation :
    RealMixedSegmentTranslationStatement hr hs m b b' t c Q hQ α D j H X := by
  intro hb h₀ h₁ h₂ hProj hα hl hD hX hH
  have hd := mixedData hr hs m b b' t c Q hQ α hb h₀ h₁ h₂ hProj hα
  exact realSegmentTensorProjection_extremal B E e σ hσ Q hQ α c S T pad
    b b' t 0 0 D j H X he disjoint grade_order hd hl hD hX hH

#check RealMixedSegmentTranslationStatement

end MixedTranslation
end Langlands.NormalizedIntertwining.Archimedean
