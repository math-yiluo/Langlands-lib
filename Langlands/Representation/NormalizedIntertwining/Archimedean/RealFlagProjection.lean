import Langlands.Representation.NormalizedIntertwining.Archimedean.RealExteriorSwapSpectrum

/-! # Block trace characters and exterior projection on real flags -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.GroupScheme.GeneralLinear Langlands.Automorphic Langlands.Automorphic.ComplexPlaceParameter
open VoganThetaParabolic
attribute [local instance 100] LieRing.ofAssociativeRing

section Trace
variable {n : ℕ} (B : BlockShape n) (c : Fin B.length → ℂ)
  (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (e : Fin n → ℤ) (Q : VoganThetaParabolic (glReal n))
  (hP : ∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val))
  (hG : ∀ i j, e i = e j → blockIndex B i = blockIndex B j)
local notation "E" => glRealPairedLieMatrix σ hσ
local notation "L" => Q.levi.complexInclusion

/-- Sum of the diagonal block traces, with coefficients `c`. -/
def realFlagTrace (X : (glReal n).complexLieAlgebra) : ℂ :=
  ∑ i, c (blockIndex B i) * E X i i

include hP hG in
private theorem trace_comm (X Y : Q.levi.group.complexLieAlgebra) :
    (∑ i, c (blockIndex B i) * (E (L X) * E (L Y)) i i) =
    (∑ i, c (blockIndex B i) * (E (L Y) * E (L X)) i i) := by
  have h := hP ⟨L X,Q.leviInLie X⟩
  rw [Q.projectionOnLevi] at h
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases hij : e i = e j
  · rw [hG i j hij, mul_comm (E (L X) i j)]
  · have hz : E (L X) i j = 0 := by
      simpa [blockDiagonalPart_apply,hij] using congrArg (fun M => M i j) h
    simp [hz]

/-- The block trace factors through a Lie character on the Levi. -/
def realFlagLeviCharacter (hP : ∀ X : Q.lie, E (L (Q.projection X)) = blockDiagonalPart ℂ e (E X.val))
    (hG : ∀ i j, e i = e j → blockIndex B i = blockIndex B j) : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ where
  toFun X := realFlagTrace B c σ hσ (L X)
  map_add' X Y := by simp [realFlagTrace, mul_add, Finset.sum_add_distrib]
  map_smul' z X := by simp [realFlagTrace, Finset.mul_sum, mul_left_comm z]
  map_lie' {X Y} := by
    simp only [realFlagTrace, LieHom.map_lie, LieEquiv.map_lie, LieRing.of_associative_ring_bracket,
      Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [trace_comm B c σ hσ e Q hP hG X Y, sub_self, mul_comm, sub_self]

include hP hG in
theorem realFlagLeviCharacter_projection (X : Q.lie) :
    realFlagLeviCharacter B c σ hσ e Q hP hG (Q.projection X) = realFlagTrace B c σ hσ X.val := by
  change realFlagTrace B c σ hσ (L (Q.projection X)) = _
  simp [realFlagTrace,hP,blockDiagonalPart_apply]

include hP hG in
theorem realFlagLeviCharacter_diagonal (hQ : ∀ X, X ∈ Q.lie ↔ (E X).BlockTriangular (OrderDual.toDual ∘ e))
    (i : Fin n) : realFlagLeviCharacter B c σ hσ e Q hP hG
      (Q.projection (realSegmentTranslationParabolicDiagonal e σ hσ Q hQ (Pi.single i 1))) = c (blockIndex B i) := by
  rw [realFlagLeviCharacter_projection]
  change (∑ j, c (blockIndex B j) * E ((E).symm (Matrix.diagonal (Pi.single i (1 : ℂ)))) j j) = _
  simp [Pi.single_apply]
end Trace

variable {r s n p M : ℕ} (hr : 0 < r) (hs : 0 < s)

/-- Two realizations from a line and its extremal twist at a common degree.
The ambient rank may be written in different ways. -/
def RealFlagRealizations (B : BlockShape n) (c : Fin B.length → ℂ)
    (e : Fin n → ℤ) (he : ∀ i, e i.rev = -e i) (S T : TranslationSubset n p)
    (hST : Disjoint S.val T.val)
    (hOrder : ∀ i j, e j ≤ e i → translationExtremalGrade S T j ≤ translationExtremalGrade S T i)
    (m : ℕ) (X : ModuleRep.{0,0,0} (glReal M).harishChandraPair) : Prop :=
  ∃ (h : M = n) (Q : VoganThetaParabolic (glReal n))
    (hQ : ∀ A, A ∈ Q.lie ↔ (glRealPairedLieMatrix Fin.revPerm Fin.rev_involutive A).BlockTriangular
      (OrderDual.toDual ∘ e)) (D : ModuleRep.{0,0,0} Q.parabolicPair) (j : ℕ)
    (H : ModuleRep.{0,0,0} (glReal n).harishChandraPair),
    let C := realSegmentExtremalCoefficient (m := m) Fin.revPerm Fin.rev_involutive e he Q hQ S T hST hOrder
    (∀ A : Q.lie, glRealPairedLieMatrix Fin.revPerm Fin.rev_involutive (Q.levi.complexInclusion (Q.projection A)) =
      blockDiagonalPart ℂ e (glRealPairedLieMatrix Fin.revPerm Fin.rev_involutive A.val)) ∧
    Nonempty (D.Space ≃ₗ[ℂ] ℂ) ∧
    (∀ A x, D.lieAction A x = realFlagTrace B c Fin.revPerm Fin.rev_involutive A.val • x) ∧
    IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j D (h ▸ X) ∧
    IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j
      (D.tensorProduct C (fun _ _ h => Q.intermediateTangent_one h)) H ∧
    IsIrreducibleGKModule H.groupAction H.lieAction

namespace PairTranslation
open private grade from Langlands.Representation.NormalizedIntertwining.Archimedean.RealPairSegmentTranslation
open private refinedPairedGrade_rev from Langlands.Representation.RealReductive.Vogan.BlockRealMergedDegree
variable (both : Bool) (m : ℕ) (b b' : ℂ) (t u : ℝ) (X : ModuleRep.{0,0,0} (glReal M).harishChandraPair)
local notation "c" => diagonal r s both m b b' t u
local notation "B" => shape hr hs
local notation "e" => refinedPairedGrade r s

abbrev Realizations := RealFlagRealizations B c e (refinedPairedGrade_rev r s)
  (first both) (last both) (disjoint both) (grade_order both) m X

theorem projection (hu : 0 ≤ u) (hut : u ≤ t) (hb : |b.re-b'.re| ≤ t-u)
    (h : Realizations hr hs both m b b' t u X) :
    RealExteriorProjectionAt (degree r s both) m (parameter hr hs both m b b' t u) X := by
  obtain ⟨h,Q,hQ,D,j,H,hP,hl,hD,hX,hH,hI⟩ := h
  have hG : ∀ i j, e i = e j → blockIndex B i = blockIndex B j := by
    intro i j
    rw [grade hr hs, grade hr hs]
    exact (by decide : ∀ a l : Fin 4, ![(2 : ℤ),1,-1,-2] a = ![(2 : ℤ),1,-1,-2] l → a = l) _ _
  let α := realFlagLeviCharacter B c Fin.revPerm Fin.rev_involutive e Q hP hG
  refine ⟨h,H,hI,realPairSegmentTranslation hr hs both m b.re b'.re t u c Q hQ α D j H _ hu hut hb
    ?_ ?_ ?_ ?_ hP (realFlagLeviCharacter_diagonal B c Fin.revPerm Fin.rev_involutive e Q hP hG hQ)
    hl ?_ hX hH⟩
  · simp [diagonal]
  · simp [diagonal]
  · simp [diagonal]
  · simp [diagonal]
  · intro A x
    rw [hD,show α (Q.projection A) = _ from realFlagLeviCharacter_projection B c Fin.revPerm Fin.rev_involutive e Q hP hG A]
end PairTranslation

namespace MixedTranslation
open private grade from Langlands.Representation.NormalizedIntertwining.Archimedean.RealMixedSegmentTranslation
variable (m : ℕ) (b b' : ℂ) (t : ℝ) (X : ModuleRep.{0,0,0} (glReal M).harishChandraPair)
local notation "c" => diagonal r s m b b' t
local notation "B" => shape hr hs
local notation "e" => mixedGrade r s

abbrev Realizations := RealFlagRealizations B c e (reversed r s) first last disjoint grade_order m X

theorem projection (hb : |b.re-b'.re| ≤ t) (h : Realizations hr hs m b b' t X) :
    RealExteriorProjectionAt r m (parameter hr hs m b b' t) X := by
  obtain ⟨h,Q,hQ,D,j,H,hP,hl,hD,hX,hH,hI⟩ := h
  have hG : ∀ i j, e i = e j → blockIndex B i = blockIndex B j := by
    intro i j
    rw [grade hr hs, grade hr hs]
    exact (by decide : ∀ a l : Fin 3, ![(1 : ℤ),0,-1] a = ![(1 : ℤ),0,-1] l → a = l) _ _
  let α := realFlagLeviCharacter B c Fin.revPerm Fin.rev_involutive e Q hP hG
  refine ⟨h,H,hI,realMixedSegmentTranslation hr hs m b.re b'.re t c Q hQ α D j H _ hb
    ?_ ?_ ?_ hP (realFlagLeviCharacter_diagonal B c Fin.revPerm Fin.rev_involutive e Q hP hG hQ)
    hl ?_ hX hH⟩
  · simp [diagonal]
  · simp [diagonal]
  · simp [diagonal]
  · intro A x
    rw [hD,show α (Q.projection A) = _ from realFlagLeviCharacter_projection B c Fin.revPerm Fin.rev_involutive e Q hP hG A]
end MixedTranslation

/-- The two projection formulas for the explicit complex diagonal characters. -/
def RealFlagProjectionStatement (m : ℕ) (b b' : ℂ) (t u : ℝ)
    (X : ModuleRep.{0,0,0} (glReal M).harishChandraPair) : Prop :=
  (∀ both, 0 ≤ u → u ≤ t → |b.re-b'.re| ≤ t-u → PairTranslation.Realizations hr hs both m b b' t u X →
    RealExteriorProjectionAt (PairTranslation.degree r s both) m (PairTranslation.parameter hr hs both m b b' t u) X) ∧
  (|b.re-b'.re| ≤ t → MixedTranslation.Realizations hr hs m b b' t X →
    RealExteriorProjectionAt r m (MixedTranslation.parameter hr hs m b b' t) X)

theorem realFlagProjection (m : ℕ) (b b' : ℂ) (t u : ℝ) (X : ModuleRep.{0,0,0} (glReal M).harishChandraPair) :
    RealFlagProjectionStatement hr hs m b b' t u X :=
  ⟨fun both => PairTranslation.projection hr hs both m b b' t u X, MixedTranslation.projection hr hs m b b' t X⟩

#check RealFlagProjectionStatement
end Langlands.NormalizedIntertwining.Archimedean
