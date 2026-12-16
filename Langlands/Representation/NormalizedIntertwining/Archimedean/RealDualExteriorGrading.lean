import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedGrading

/-! # Induced subquotients from an arbitrary scalar degree -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear LeviTensor
open scoped TensorProduct
open private gradedRelation_exists coefficient_split degree_preserved first_raises
  realFactorAction_bracket from Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedGrading
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} {B : BlockShape N} (π π' : Blocks ℝ B) (s s' : Fin B.length → ℂ)
  (F : ModuleRep.{0,0,0} (glReal N).harishChandraPair)
  (i : kFiniteLeviProduct π' →ₗ[ℂ] ↥(kFiniteLeviProduct π) ⊗[ℂ] F.Space)
local notation "Mat" => Matrix (Fin N) (Fin N) ℝ
local notation "D" => realFactorAction π F (realFirstProjector B)
local notation "L" => realTensorCoefficientDerivative π s F

/-- A compact Levi embedding in a single eigenspace of the first block projector
that intertwines the diagonal derivatives gives an induced tensor subquotient. -/
def RealDualExteriorGrading (c : ℂ) [FiniteDimensional ℂ F.Space] : Prop :=
  B.length = 2 → Function.Injective i → (∀ y, D (i y) = c • i y) →
  (∀ q y, i (compactLeviProductRep π' q y) = realLeviTensorAction π F q (i y)) →
  (∀ a : Mat, ∀ y, L (realDiagonalPart B a) (i y) = i (realLeviDerivative π' s' a y)) →
  (realInducedPairModule π' s').OccursAsSubquotient (realInducedTensorModule π s F)

theorem realDualExteriorGrading (c : ℂ) [FiniteDimensional ℂ F.Space] :
    RealDualExteriorGrading π π' s s' F i c := by
  intro hB hi hd hk hl
  let : AddCommGroup (↥(kFiniteLeviProduct π) ⊗[ℂ] F.Space) := Module.addCommMonoidToAddCommGroup ℂ
  let D' := D - c • (1 : Module.End ℂ (↥(kFiniteLeviProduct π) ⊗[ℂ] F.Space))
  have hz (y) : D' (i y) = 0 := by
    simp only [D', LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hd, sub_self]
  obtain ⟨S, hsec, huniq, hstable⟩ := gradedRelation_exists i D' hi hz
  refine realInducedTensorGraph π π' s s' F i S hk hsec huniq ?_
  intro a ha x y h
  have heval := realInducedEvaluationDerivative π s F a ha x
  rw [coefficient_split] at heval
  rw [heval, realInducedEvaluation_lie π' s' ha]
  refine hstable (realLeviDerivative π' s' a) (L (realDiagonalPart B a))
    (realFactorAction π F (a-realDiagonalPart B a)) (hl a) ?_ ?_ _ _ h
  · intro z
    simp only [D', LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_sub, map_smul, degree_preserved]
  · intro z
    have he := realFactorAction_bracket π F (realFirstProjector B) (a-realDiagonalPart B a) z
    rw [first_raises B hB ha] at he
    simp only [D', LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_sub, map_smul, he, sub_add_eq_add_sub]

#check RealDualExteriorGrading
end Langlands.NormalizedIntertwining.Archimedean
