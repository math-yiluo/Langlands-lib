import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedEvaluationDerivative
import Langlands.Representation.RealReductive.Vogan.GradedParabolicSubquotient

/-! # The two-block grading on the coefficient of an induced tensor -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear LeviTensor
open scoped TensorProduct
open private ModuleRep.degreeZero_disjoint ModuleRep.preservesGrades from
  Langlands.Representation.RealReductive.Vogan.GradedParabolicSubquotient
attribute [local instance 100] LieRing.ofAssociativeRing

section Relation
variable {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  (i : U →ₗ[ℂ] W) (D : Module.End ℂ W)

private def gradedRelation : Submodule ℂ (W × U) :=
  (ModuleRep.positiveGradeSpace D).comap (LinearMap.fst ℂ W U - i.comp (LinearMap.snd ℂ W U))

private theorem gradedRelation_section (y : U) : (i y,y) ∈ gradedRelation i D := by
  change i y - i y ∈ ModuleRep.positiveGradeSpace D
  rw [sub_self]
  exact Submodule.zero_mem _

private theorem gradedRelation_unique (hi : Function.Injective i) (hd : ∀ y, D (i y) = 0)
    (y : U) (hy : (0,y) ∈ gradedRelation i D) : y = 0 := by
  change 0 - i y ∈ ModuleRep.positiveGradeSpace D at hy
  rw [zero_sub, Submodule.neg_mem_iff] at hy
  apply hi
  rw [map_zero]
  exact Submodule.disjoint_def.mp (ModuleRep.degreeZero_disjoint D) _
    (by rw [Module.End.mem_eigenspace_iff, hd, zero_smul]) hy

private theorem gradedRelation_stable (hd : ∀ y, D (i y) = 0)
    (A : Module.End ℂ U) (L R : Module.End ℂ W) (hi : ∀ y, L (i y) = i (A y))
    (hl : ∀ x, D (L x) = L (D x)) (hr : ∀ x, D (R x) = R (D x) + R x)
    (x : W) (y : U) (h : (x,y) ∈ gradedRelation i D) :
    (L x + R x,A y) ∈ gradedRelation i D := by
  let S := ModuleRep.positiveGradeSpace D
  change x - i y ∈ S at h
  have hy : R (i y) ∈ S := by
    apply (le_iSup (fun k : ℕ => D.eigenspace ((k : ℂ) + 1)) 0)
    rw [Module.End.mem_eigenspace_iff, hr, hd, map_zero, zero_add, Nat.cast_zero, zero_add, one_smul]
  change L x + R x - i (A y) ∈ S
  have he : L x + R x - i (A y) = L (x-i y) + R (x-i y) + R (i y) := by
    rw [map_sub, map_sub, hi]; abel
  rw [he]
  exact S.add_mem (S.add_mem (ModuleRep.preservesGrades D L 0 (fun x => by simp [hl]) h)
    (ModuleRep.preservesGrades D R 1 (fun x => by simp [hr]) h)) hy
end Relation

private theorem gradedRelation_exists {U W : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommMonoid W] [Module ℂ W] (i : U →ₗ[ℂ] W) (D : Module.End ℂ W)
    (hi : Function.Injective i) (hd : ∀ y, D (i y) = 0) :
    ∃ S : Submodule ℂ (W × U), (∀ y, (i y,y) ∈ S) ∧ (∀ y, (0,y) ∈ S → y = 0) ∧
      ∀ (A : Module.End ℂ U) (L R : Module.End ℂ W), (∀ y, L (i y) = i (A y)) →
        (∀ x, D (L x) = L (D x)) → (∀ x, D (R x) = R (D x) + R x) →
        ∀ x y, (x,y) ∈ S → (L x + R x,A y) ∈ S := by
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  exact ⟨gradedRelation i D, gradedRelation_section i D, gradedRelation_unique i D hi hd,
    gradedRelation_stable i D hd⟩


variable {N : ℕ} (B : BlockShape N)
local notation "Mat" => Matrix (Fin N) (Fin N) ℝ

/-- The central direction of the first factor of the Levi. -/
def realFirstProjector : Mat :=
  Matrix.diagonal fun j => if (B.coordinateBlock j).val = 0 then 1 else 0

/-- Retain only the diagonal blocks. -/
def realDiagonalPart (a : Mat) : Mat :=
  Matrix.of fun j k => if B.coordinateBlock j = B.coordinateBlock k then a j k else 0

private theorem realDiagonalPart_same (a : Mat) (j : Fin B.length) :
    diagBlock B (realDiagonalPart B a) j = diagBlock B a j := by
  ext k l
  simp [diagBlock, realDiagonalPart, coordinateBlock_index]

private theorem first_commutes (a : Mat) :
    ⁅realFirstProjector B, realDiagonalPart B a⁆ = 0 := by
  ext j k
  rw [LieRing.of_associative_ring_bracket, Matrix.sub_apply, realFirstProjector,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : B.coordinateBlock j = B.coordinateBlock k <;> simp [realDiagonalPart, h, mul_comm]

private theorem first_raises (hB : B.length = 2) {a : Mat} (ha : a.BlockTriangular B.coordinateBlock) :
    ⁅realFirstProjector B, a - realDiagonalPart B a⁆ = a - realDiagonalPart B a := by
  ext j k
  rw [LieRing.of_associative_ring_bracket, Matrix.sub_apply, realFirstProjector,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply]
  rcases lt_trichotomy (B.coordinateBlock j) (B.coordinateBlock k) with h|h|h
  · have hj : (B.coordinateBlock j).val = 0 := by omega
    have hk : (B.coordinateBlock k).val ≠ 0 := by omega
    simp [hj,hk]
  · simp [realDiagonalPart,h]
  · simp [realDiagonalPart,h.ne',ha h]

variable {B} (π π' : Blocks ℝ B) (s s' : Fin B.length → ℂ)
  (F : ModuleRep.{0,0,0} (glReal N).harishChandraPair)
local notation "M" => (kFiniteLeviProduct π : Type)
local notation "E" => M ⊗[ℂ] F.Space

def realFactorAction (a : Mat) : Module.End ℂ E :=
  LinearMap.lTensor M (F.lieAction (realBlockDirection a))

private theorem realFactorAction_bracket (a b : Mat) (x : E) :
    realFactorAction π F a (realFactorAction π F b x) =
      realFactorAction π F b (realFactorAction π F a x) + realFactorAction π F ⁅a,b⁆ x := by
  have he : ⁅realBlockDirection a, realBlockDirection b⁆ = realBlockDirection ⁅a,b⁆ := by
    rw [realBlockDirection, realBlockDirection, LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
    rfl
  have hh := F.lieAction.map_lie (realBlockDirection a) (realBlockDirection b)
  rw [he] at hh
  have hv (y : F.Space) : F.lieAction (realBlockDirection a) (F.lieAction (realBlockDirection b) y) =
      F.lieAction (realBlockDirection b) (F.lieAction (realBlockDirection a) y) +
      F.lieAction (realBlockDirection ⁅a,b⁆) y := by
    rw [hh, LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, add_comm, sub_add_cancel]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add]; rw [hx, hy, add_add_add_comm]
  | tmul x y =>
    simp only [realFactorAction, LinearMap.lTensor_tmul, hv, TensorProduct.tmul_add]

private theorem realFactorAction_zero (x : E) : realFactorAction π F 0 x = 0 := by
  have hz : realBlockDirection (0 : Mat) = 0 := by
    change (1 : ℂ) ⊗ₜ[ℝ] (0 : (glReal N).lieAlgebra) = _
    rw [TensorProduct.tmul_zero]
  simp [realFactorAction, hz]

private theorem realFactorAction_add (a b : Mat) (x : E) :
    realFactorAction π F (a+b) x = realFactorAction π F a x + realFactorAction π F b x := by
  have he : realBlockDirection (a+b) = realBlockDirection a + realBlockDirection b := by
    rw [realBlockDirection, realBlockDirection, realBlockDirection, ← TensorProduct.tmul_add]
    rfl
  simp only [realFactorAction, he, map_add, LinearMap.lTensor_add, LinearMap.add_apply]

local notation "D" => realFactorAction π F (realFirstProjector B)
local notation "L" => realTensorCoefficientDerivative π s F

private theorem degree_preserved (a : Mat) (x : E) :
    D (L (realDiagonalPart B a) x) = L (realDiagonalPart B a) (D x) := by
  have hc := realFactorAction_bracket π F (realFirstProjector B) (realDiagonalPart B a) x
  rw [first_commutes, realFactorAction_zero, add_zero] at hc
  let T := LinearMap.rTensor F.Space (realLeviDerivative π s (realDiagonalPart B a))
  have ht (y : E) : D (T y) = T (D y) := by
    induction y using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul z w => simp only [T, realFactorAction, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
  change D (T x + realFactorAction π F (realDiagonalPart B a) x) =
    T (D x) + realFactorAction π F (realDiagonalPart B a) (D x)
  rw [map_add, hc, ht]

private theorem leviDerivative_diagonalPart (a : Mat) :
    realLeviDerivative π s (realDiagonalPart B a) = realLeviDerivative π s a := by
  simp only [realLeviDerivative, realDiagonalPart_same]

private theorem coefficient_split (a : Mat) (x : E) :
    L a x = L (realDiagonalPart B a) x + realFactorAction π F (a - realDiagonalPart B a) x := by
  have he := realFactorAction_add π F (realDiagonalPart B a) (a - realDiagonalPart B a) x
  rw [add_sub_cancel] at he
  simp only [realTensorCoefficientDerivative, LinearMap.add_apply, leviDerivative_diagonalPart]
  rw [add_assoc]
  exact congrArg (_ + ·) he

variable (i : kFiniteLeviProduct π' →ₗ[ℂ] ↥(kFiniteLeviProduct π) ⊗[ℂ] F.Space)

set_option maxHeartbeats 2000000 in
/-- A compact Levi section in degree zero intertwining the normalized diagonal
operators suffices to realize the second induction as a tensor subquotient. -/
def RealInducedGradingStatement [FiniteDimensional ℂ F.Space] : Prop :=
  B.length = 2 → Function.Injective i → (∀ y, D (i y) = 0) →
  (∀ q y, i (compactLeviProductRep π' q y) = realLeviTensorAction π F q (i y)) →
  (∀ a : Mat, ∀ y, L (realDiagonalPart B a) (i y) = i (realLeviDerivative π' s' a y)) →
  (realInducedPairModule π' s').OccursAsSubquotient (realInducedTensorModule π s F)

set_option maxHeartbeats 1500000 in
theorem realInducedGrading [FiniteDimensional ℂ F.Space] :
    RealInducedGradingStatement π π' s s' F i := by
  intro hB hi hd hk hl
  obtain ⟨S, hsec, huniq, hstable⟩ := gradedRelation_exists i D hi hd
  refine realInducedTensorGraph π π' s s' F i S hk hsec huniq ?_
  intro a ha x y h
  have heval := realInducedEvaluationDerivative π s F a ha x
  rw [coefficient_split] at heval
  rw [heval, realInducedEvaluation_lie π' s' ha]
  refine hstable (realLeviDerivative π' s' a) (L (realDiagonalPart B a))
    (realFactorAction π F (a-realDiagonalPart B a)) (hl a) (degree_preserved π s F a) ?_ _ _ h
  intro z
  have he := realFactorAction_bracket π F (realFirstProjector B) (a-realDiagonalPart B a) z
  rw [first_raises B hB ha] at he
  exact he

#check RealInducedGradingStatement
end Langlands.NormalizedIntertwining.Archimedean
