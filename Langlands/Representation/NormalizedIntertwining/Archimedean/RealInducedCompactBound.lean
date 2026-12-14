import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentCompactBound
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedGrading

/-! # A compact bound from the first block grading -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear LeviTensor
open Langlands.GroupScheme.GeneralLinear Langlands.Automorphic Langlands.Geometric
open Langlands.Automorphic.ComplexPlaceParameter UniversalEnvelopingAlgebra
open scoped TensorProduct
open private ModuleRep.degreeZero_disjoint ModuleRep.preservesGrades from
  Langlands.Representation.RealReductive.Vogan.GradedParabolicSubquotient
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The positive integral grades, using the additive structure supplied by complex scalars. -/
def realPositiveGrades {W : Type} [AddCommMonoid W] [Module ℂ W]
    (D : Module.End ℂ W) : Submodule ℂ W :=
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  ModuleRep.positiveGradeSpace D

private theorem extract_zero {U W : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommMonoid W] [Module ℂ W] (i : U →ₗ[ℂ] W) (D : Module.End ℂ W)
    (hi : Function.Injective i) (hd : ∀ y, D (i y) = 0) :
    ∃ r : W →ₗ[ℂ] U, (∀ y, r (i y) = y) ∧ (∀ w ∈ realPositiveGrades D, r w = 0) := by
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  let P := realPositiveGrades D
  have hi' : LinearMap.ker (P.mkQ.comp i) = ⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    rw [LinearMap.mem_ker,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hy
    apply hi
    rw [map_zero]
    exact Submodule.disjoint_def.mp (ModuleRep.degreeZero_disjoint D) _
      (by rw [Module.End.mem_eigenspace_iff, hd, zero_smul]) hy
  obtain ⟨p,hp⟩ := (P.mkQ.comp i).exists_leftInverse_of_injective hi'
  refine ⟨p.comp P.mkQ,fun y => DFunLike.congr_fun hp y,?_⟩
  intro w hw
  rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero P).mpr hw,map_zero]

private theorem positive_of_commute {W : Type} [AddCommMonoid W] [Module ℂ W]
    (D A : Module.End ℂ W) (h : ∀ x, D (A x) = A (D x)) (x : W)
    (hx : x ∈ realPositiveGrades D) : A x ∈ realPositiveGrades D :=
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  ModuleRep.preservesGrades D A 0 (fun y => by rw [h,Nat.cast_zero,zero_smul,add_zero]) hx

variable {N : ℕ} {B : BlockShape N} (π π' : Blocks ℝ B) (s s' : Fin B.length → ℂ)
  (F : ModuleRep.{0,0,0} (glReal N).harishChandraPair)
local notation "R" => glReal N
local notation "V" => realInducedTensorModule π s F
local notation "c" => LinearMap.rTensor F.Space (realInducedEvaluation π s)
local notation "D" => realFactorAction π F (realFirstProjector B)
local notation "P" => realPositiveGrades D
local notation "E" => (kFiniteLeviProduct π : Type) ⊗[ℂ] F.Space

private theorem fixed_projector (q : leviCompact ℝ B) :
    (R).pairAdjoint (realCompactLeviMap B q) (realBlockDirection (realFirstProjector B)) =
      realBlockDirection (realFirstProjector B) := by
  let g := B.leviEmbedding ℝ q.val
  have h : g.val * realFirstProjector B = realFirstProjector B * g.val := by
    ext a b
    rw [realFirstProjector,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases hab : B.coordinateBlock a = B.coordinateBlock b
    · rw [hab,mul_comm]
    · have he : g.val a b = 0 := by
        obtain ⟨⟨j,x⟩, rfl⟩ := B.indexEquiv.surjective a
        obtain ⟨⟨k,y⟩, rfl⟩ := B.indexEquiv.surjective b
        exact B.leviEmbedding_apply_ne ℝ q.val x y (by simpa [BlockShape.coordinateBlock] using hab)
      rw [he,mul_zero,zero_mul]
  rw [VoganThetaParabolic.pairAdjoint_eq_complexAdjoint,realBlockDirection,(R).complexAdjoint_tmul]
  congr 1
  apply Subtype.ext
  rw [(R).coe_adjoint_apply,glReal.toUnits_apply]
  change g.val * realFirstProjector B * (g⁻¹).val = realFirstProjector B
  rw [h,mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]

private theorem positive_levi (q : leviCompact ℝ B) (x : E) (hx : x ∈ P) :
    realLeviTensorAction π F q x ∈ P := by
  refine positive_of_commute (W := E) D (realLeviTensorAction π F q) ?_ x hx
  intro z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add,hz,hw]
  | tmul u v =>
    have he := F.isGKModule.2.2.2 (realCompactLeviMap B q) (realBlockDirection (realFirstProjector B)) v
    change _ = F.lieAction ((R).pairAdjoint _ _) _ at he
    rw [fixed_projector] at he
    simp only [realLeviTensorAction,tensorKRepresentation_tmul,realFactorAction,LinearMap.lTensor_tmul,
      MonoidHom.comp_apply,he]

private theorem tensor_eval_levi (q : leviCompact ℝ B) (x : (V).Space) :
    c ((V).groupAction (realCompactLeviMap B q) x) = realLeviTensorAction π F q (c x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul u v =>
    change c (tensorKRepresentation (realInducedPairModule π s).groupAction F.groupAction _ _) = _
    rw [tensorKRepresentation_tmul,LinearMap.rTensor_tmul,realInducedEvaluation_levi,
      LinearMap.rTensor_tmul,realLeviTensorAction,tensorKRepresentation_tmul]
    rfl

/-- The enveloping center acts by compact intertwiners on every real pair module. -/
theorem realPair_center_compact (H : ModuleRep.{0,0,0} (glReal N).harishChandraPair)
    (z : (R).envelopingCenter) (k : (R).maximalCompact) (x : H.Space) :
    lift ℂ H.lieAction z.val (H.groupAction k x) = H.groupAction k (lift ℂ H.lieAction z.val x) :=
  (center_intertwines_of_restricted_adjoint H
    (connectedRealPointsInnerType _ _ (glReal N) (glRealConnectedRealPoints N)) id
    (fun _ _ => rfl) z).1 k x

variable (i : kFiniteLeviProduct π' →ₗ[ℂ] ↥(kFiniteLeviProduct π) ⊗[ℂ] F.Space) (χ : (glReal N).envelopingCenter →ₐ[ℂ] ℂ)

/-- One central element moves evaluations into the selected coefficient modulo
positive grades. Another kills the subspace with only positive evaluations. -/
def RealInducedCompactBoundStatement : Prop :=
  Function.Injective i → (∀ y, D (i y) = 0) →
  (∀ q y, i (compactLeviProductRep π' q y) = realLeviTensorAction π F q (i y)) →
  ∀ z w : (R).envelopingCenter, χ z = 1 → χ w = 1 →
  (∀ x, c (lift ℂ (V).lieAction z.val x) ∈ LinearMap.range i ⊔ P) →
  (∀ x, (∀ k, c ((V).groupAction k x) ∈ P) → lift ℂ (V).lieAction w.val x = 0) →
  RealSegmentCompactBound χ V (realInducedPairModule π' s')

theorem realInducedCompactBound : RealInducedCompactBoundStatement π π' s s' F i χ := by
  intro hi hd hk z w hz hw hmove hkill
  obtain ⟨r,hri,hrp⟩ := extract_zero i D hi hd
  let t := r.comp ((c).comp (lift ℂ (V).lieAction z.val))
  have he (x : (V).Space) : ∃ p ∈ P, c (lift ℂ (V).lieAction z.val x) = i (t x) + p := by
    obtain ⟨_,⟨y,rfl⟩,p,hp,e⟩ := Submodule.mem_sup.mp (hmove x)
    have ht : t x = y := by
      change r (c (lift ℂ (V).lieAction z.val x)) = y
      rw [← e,map_add,hri,hrp p hp,add_zero]
    exact ⟨p,hp,by rw [ht,e]⟩
  have ht (q : leviCompact ℝ B) (x : (V).Space) :
      t ((V).groupAction (realCompactLeviMap B q) x) = compactLeviProductRep π' q (t x) := by
    obtain ⟨p,hp,h⟩ := he x
    change r (c (lift ℂ (V).lieAction z.val ((V).groupAction (realCompactLeviMap B q) x))) = _
    rw [realPair_center_compact,tensor_eval_levi,h,map_add,← hk,map_add,hri,
      hrp _ (positive_levi π F q p hp),add_zero]
  obtain ⟨f,hf,heval⟩ := realCompactEvaluation π' s' V t ht
  refine ⟨w*z,f,by rw [map_mul,hw,hz,one_mul],hf,?_⟩
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  change lift ℂ (V).lieAction (w.val * z.val) x = 0
  rw [map_mul,Module.End.mul_apply]
  apply hkill
  intro k
  rw [← realPair_center_compact]
  obtain ⟨p,hp,h⟩ := he ((V).groupAction k x)
  rw [h,← heval,LinearMap.comp_apply,hf,hx,map_zero,map_zero,map_zero,zero_add]
  exact hp

#check RealInducedCompactBoundStatement
end Langlands.NormalizedIntertwining.Archimedean
