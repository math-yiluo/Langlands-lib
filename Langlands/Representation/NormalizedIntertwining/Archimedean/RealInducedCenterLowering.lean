import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedCompactBound

/-! # Central lowering on coefficients of real induction -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear LeviTensor Langlands.Automorphic
open UniversalEnvelopingAlgebra
open scoped TensorProduct
open private ModuleRep.preservesGrades from Langlands.Representation.RealReductive.Vogan.GradedParabolicSubquotient
open private degree_preserved coefficient_split first_raises realFactorAction_bracket from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedGrading
open private tensorEvaluation_group from Langlands.Representation.RealReductive.Vogan.PairModuleTensorAdjunction
open private tensorEvaluation_rTensor from Langlands.Representation.RealReductive.Vogan.CoinductionTensor
open private isGKModule_restrict from Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthReductionProof
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} {B : BlockShape N} (π : Blocks ℝ B) (s : Fin B.length → ℂ)
  (F : ModuleRep.{0,0,0} (glReal N).harishChandraPair)
local notation "R" => glReal N
local notation "Mat" => Matrix (Fin N) (Fin N) ℝ
local notation "V" => realInducedTensorModule π s F
local notation "c" => LinearMap.rTensor F.Space (realInducedEvaluation π s)
local notation "D" => realFactorAction π F (realFirstProjector B)
local notation "P" => realPositiveGrades D
local notation "E" => (kFiniteLeviProduct π : Type) ⊗[ℂ] F.Space
local notation "L" => realTensorCoefficientDerivative π s F

/-- Lower every parabolic evaluation into the specified smaller space by a
central element whose scalar at the chosen character is one. -/
def RealInducedCenterLowers (χ : (glReal N).envelopingCenter →ₐ[ℂ] ℂ)
    (S T : Submodule ℂ E) : Prop :=
  ∃ z : (R).envelopingCenter, χ z = 1 ∧ ∀ (X : ModuleRep.{0,0,0} (glReal N).harishChandraPair)
    (f : X.Space →ₗ[ℂ] E),
    (∀ a : Mat, a.BlockTriangular B.coordinateBlock → ∀ x,
      f (X.lieAction (realBlockDirection a) x) = L a (f x)) →
    (∀ x, f x ∈ S) → ∀ x, f (lift ℂ X.lieAction z.val x) ∈ T

variable {π s F} {χ : (glReal N).envelopingCenter →ₐ[ℂ] ℂ} {S T U : Submodule ℂ (↥(kFiniteLeviProduct π) ⊗[ℂ] F.Space)}

theorem RealInducedCenterLowers.trans (h : RealInducedCenterLowers π s F χ S T)
    (h' : RealInducedCenterLowers π s F χ T U) : RealInducedCenterLowers π s F χ S U := by
  obtain ⟨z,hz,h⟩ := h
  obtain ⟨w,hw,h'⟩ := h'
  refine ⟨z*w,by rw [map_mul,hz,hw,one_mul],?_⟩
  intro X f hf hS x
  change f (lift ℂ X.lieAction (z.val * w.val) x) ∈ U
  rw [map_mul,Module.End.mul_apply]
  refine h' X (f.comp (lift ℂ X.lieAction z.val)) ?_ (h X f hf hS) _
  intro a ha y
  rw [LinearMap.comp_apply,lift_center_commutes_lie,hf a ha,LinearMap.comp_apply]

variable (π s F)

theorem realInducedTensorEvaluation_separates [FiniteDimensional ℂ F.Space] (x : (V).Space)
    (hx : ∀ k, c ((V).groupAction k x) = 0) : x = 0 := by
  let Y := realInducedPairModule π s
  apply (tensorDualEvaluationEquiv Y.Space F.Space).injective
  rw [LinearEquiv.map_zero]
  apply LinearMap.ext
  intro ℓ
  apply realInducedEvaluation_separates π s
  intro k
  have he := tensorEvaluation_group Y F k x (F.groupAction.dual k ℓ)
  rw [F.groupAction.dual.inv_self_apply] at he
  rw [← he,← tensorEvaluation_rTensor]
  change tensorDualEvaluationEquiv _ F.Space (c ((V).groupAction k x)) _ = _
  rw [hx,LinearEquiv.map_zero,LinearMap.zero_apply]

private theorem positive_split {W : Type} [AddCommMonoid W] [Module ℂ W]
    (d l r : Module.End ℂ W) (hl : ∀ x, d (l x) = l (d x)) (hr : ∀ x, d (r x) = r (d x) + r x)
    (x : W) (hx : x ∈ realPositiveGrades d) : l x + r x ∈ realPositiveGrades d := by
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  exact (realPositiveGrades d).add_mem (ModuleRep.preservesGrades d l 0 (fun y => by simp [hl]) hx)
    (ModuleRep.preservesGrades d r 1 (fun y => by simp [hr]) hx)

private theorem positive_upper (hB : B.length = 2) (a : Mat) (ha : a.BlockTriangular B.coordinateBlock)
    (x : E) (hx : x ∈ P) : L a x ∈ P := by
  rw [coefficient_split]
  refine positive_split D (L (realDiagonalPart B a)) (realFactorAction π F (a-realDiagonalPart B a))
    (degree_preserved π s F a) ?_ x hx
  intro y
  rw [realFactorAction_bracket,first_raises B hB ha]

/-- Vectors whose compact translates always evaluate in strictly positive grades. -/
def realPositiveEvaluations : Submodule ℂ (V).Space :=
  ⨅ k : (R).maximalCompact, (P).comap ((c).comp ((V).groupAction k))

local notation "W₊" => realPositiveEvaluations π s F

theorem mem_realPositiveEvaluations (x : (V).Space) :
    x ∈ W₊ ↔ ∀ k, c ((V).groupAction k x) ∈ P := Submodule.mem_iInf _

private theorem positive_stable (hB : B.length = 2) :
    PlaceComponent.IsStable (V).groupAction (V).lieAction W₊ := by
  have hk (k : (R).maximalCompact) (x : (V).Space) (hx : x ∈ W₊) : (V).groupAction k x ∈ W₊ := by
    rw [mem_realPositiveEvaluations] at hx ⊢
    intro l
    rw [← Module.End.mul_apply,← map_mul]
    exact hx _
  refine ⟨hk,?_⟩
  intro a x hx
  rw [mem_realPositiveEvaluations]
  intro k
  rw [(V).isGKModule.2.2.2]
  let y := (V).groupAction k x
  have hy := (mem_realPositiveEvaluations π s F y).mp (hk k x hx)
  let A := (LinearMap.applyₗ («R» := ℂ) y).comp (V).lieAction.toLinearMap
  apply realUpperDirections_span B ((P).comap ((c).comp A))
  · rintro _ ⟨b,hb,rfl⟩
    change c ((V).lieAction (realBlockDirection b) y) ∈ P
    rw [realInducedEvaluationDerivative π s F b hb]
    exact positive_upper π s F hB b hb _ (by simpa only [map_one,Module.End.one_apply] using hy 1)
  · intro γ b hb
    let Q : Submodule ℂ (V).Space := (P).comap c
    change (V).lieAction b y ∈ Q
    rw [← Submodule.Quotient.mk_eq_zero Q, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro f
    have hd := (V).isGKModule.2.2.1 γ b hb y (f.comp Q.mkQ)
    refine hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_)
    apply Filter.Eventually.of_forall
    intro t
    change (f.comp Q.mkQ) ((V).groupAction (γ t) y) = 0
    rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero Q).mpr (hy (γ t)),map_zero]

variable (π' : Blocks ℝ B) (s' : Fin B.length → ℂ)
  (i : kFiniteLeviProduct π' →ₗ[ℂ] ↥(kFiniteLeviProduct π) ⊗[ℂ] F.Space)
  (χ : (glReal N).envelopingCenter →ₐ[ℂ] ℂ)

/-- Lowering above and below the selected degree-zero coefficient implies
the compact bound for the actual induction. -/
def RealInducedCenterLoweringStatement [FiniteDimensional ℂ F.Space] : Prop :=
  B.length = 2 → Function.Injective i → (∀ y, D (i y) = 0) →
  (∀ q y, i (compactLeviProductRep π' q y) = realLeviTensorAction π F q (i y)) →
  RealInducedCenterLowers π s F χ ⊤ (LinearMap.range i ⊔ P) →
  RealInducedCenterLowers π s F χ P ⊥ →
  RealSegmentCompactBound χ V (realInducedPairModule π' s')

theorem realInducedCenterLowering [FiniteDimensional ℂ F.Space] :
    RealInducedCenterLoweringStatement π s F π' s' i χ := by
  rintro hB hi hd hk ⟨z,hz,h⟩ ⟨w,hw,g⟩
  refine realInducedCompactBound π π' s s' F i χ hi hd hk z w hz hw
    (h V c (realInducedEvaluationDerivative π s F) (fun _ => Submodule.mem_top)) ?_
  intro x hx
  have hs := positive_stable π s F hB
  let X : ModuleRep.{0,0,0} (glReal N).harishChandraPair :=
    { Space := W₊
      groupAction := PlaceComponent.restrictCompact hs
      lieAction := PlaceComponent.restrictLie hs
      isGKModule := isGKModule_restrict _ hs (V).isGKModule }
  have he (y : X.Space) : c (lift ℂ (V).lieAction w.val ((W₊).subtype y)) = 0 := by
    rw [← lift_apply_map_of_intertwines X.lieAction (V).lieAction (W₊).subtype (fun _ _ => rfl)]
    refine g X ((c).comp (W₊).subtype) (fun a ha u => realInducedEvaluationDerivative π s F a ha _) ?_ y
    intro u
    have ht := (mem_realPositiveEvaluations π s F u.val).mp u.property 1
    simpa only [map_one,Module.End.one_apply] using! ht
  apply realInducedTensorEvaluation_separates π s F
  intro k
  rw [← realPair_center_compact]
  exact he ⟨_,hs.1 k x ((mem_realPositiveEvaluations π s F x).mpr hx)⟩

#check RealInducedCenterLoweringStatement
end Langlands.NormalizedIntertwining.Archimedean
