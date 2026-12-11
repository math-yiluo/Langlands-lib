import Langlands.Representation.Archimedean.CoverInducedCompactHaarProjection

/-! # Split quotients of the minimal smooth compact picture -/

noncomputable section

open Function MeasureTheory Set TopologicalSpace
open Langlands.Analysis Langlands.RealReductive

namespace Langlands.Archimedean

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 1100] Module.complexToReal NormedSpace.complexToReal

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (hp : IsFiniteCentralCover p)
  (S P : ParabolicPair R) (hS : IsMinimalParabolicPair S)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  (τ : S.coverM p →* (W →L[ℂ] W)) (hτ : ∀ m v, ‖τ m v‖ = ‖v‖)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (σ : P.coverM p →* (V →L[ℂ] V)) (hσ : ∀ m v, ‖σ m v‖ = ‖v‖)
  [T2Space (R.coverMaximalCompact p)] [CompactSpace (R.coverMaximalCompact p)]
  [MeasurableSpace (R.coverMaximalCompact p)] [BorelSpace (R.coverMaximalCompact p)]
  [SecondCountableTopology (R.coverMaximalCompact p)]
  (μ : Measure (R.coverMaximalCompact p)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

local notation "K" => R.coverMaximalCompact p
local notation "X" => InducedFamilyCompactPicture p S τ
local notation "Y" => InducedFamilyCompactPicture p P σ

/-- Every continuous compact-equivariant surjection from a minimal smooth
compact picture with isometric Hilbert inducing data to a smooth compact
picture with isometric Banach inducing data admits a continuous linear
section commuting with the compact action. -/
def inducedFamilyCompactEquivariantRightInverse (A : X →L[ℂ] Y)
    (hA : ∀ (k : K) (x : X), A (inducedFamilyCompactAction p S τ k x) =
      inducedFamilyCompactAction p P σ k (A x)) (hSurj : Surjective A) :
    {L : Y →L[ℂ] X // RightInverse L A ∧
      ∀ k y, L (inducedFamilyCompactAction p P σ k y) =
        inducedFamilyCompactAction p S τ k (L y)} := by
  let : UniformSpace X := coverInducedCompactUniformSpace p S hp τ
  let : IsUniformAddGroup X := isUniformAddGroup_coverInducedCompactPicture p S hp τ
  let : T2Space X := t2Space_coverInducedCompactPicture p S hp τ
  let : PolynormableSpace ℝ X := polynormableSpace_coverInducedCompactPicture p S hp τ
  let : ContinuousSMul ℂ X := continuousSMul_inducedFamilyCompactPicture p S hp τ
  let : ContinuousSMul ℝ X := IsScalarTower.continuousSMul ℂ
  let : FirstCountableTopology X := firstCountableTopology_coverInducedCompactPicture p S hp τ
  let : CompleteSpace X := completeSpace_coverInducedCompactPicture p S hp τ hτ
  let : UniformSpace Y := coverInducedCompactUniformSpace p P hp σ
  let : IsUniformAddGroup Y := isUniformAddGroup_coverInducedCompactPicture p P hp σ
  let : T2Space Y := t2Space_coverInducedCompactPicture p P hp σ
  let : PolynormableSpace ℝ Y := polynormableSpace_coverInducedCompactPicture p P hp σ
  let : ContinuousSMul ℂ Y := continuousSMul_inducedFamilyCompactPicture p P hp σ
  let : ContinuousSMul ℝ Y := IsScalarTower.continuousSMul ℂ
  let : FirstCountableTopology Y := firstCountableTopology_coverInducedCompactPicture p P hp σ
  let : CompleteSpace Y := completeSpace_coverInducedCompactPicture p P hp σ hσ
  let : IsCompletelyMetrizableSpace Y :=
    isCompletelyMetrizableSpace_coverInducedCompactPicture p P hp σ hσ
  have hker (k : K) (x : X) (hx : x ∈ A.ker) :
      inducedFamilyCompactContinuousAction p S hp τ k x ∈ A.ker := by
    have hx₀ : A x = 0 := hx
    change A (inducedFamilyCompactAction p S τ k x) = 0
    rw [hA k x, hx₀, map_zero]
  let r := inducedFamilyCompactHaarRetraction p S hp τ hτ μ hS A.ker A.isClosed_ker hker
  let B : X →L[ℂ] Y × A.ker := A.prod r.val
  let inl : Y →L[ℂ] Y × A.ker := ContinuousLinearMap.inl ℂ Y A.ker
  have hB : Injective B := by
    intro x y hxy
    have h₁ : A x = A y := congrArg Prod.fst hxy
    have h₂ : r.val x = r.val y := congrArg Prod.snd hxy
    let z : A.ker := ⟨x - y, by
      change A (x - y) = 0
      rw [map_sub, h₁, sub_self]⟩
    have hz : r.val (x - y) = z := r.property.2 z
    rw [map_sub, h₂, sub_self] at hz
    exact sub_eq_zero.mp (congrArg Subtype.val hz.symm)
  have hrange (y : Y) : ∃ x, B x = inl y := by
    obtain ⟨x, hx⟩ := hSurj y
    refine ⟨x - (r.val x : X), Prod.ext ?_ ?_⟩
    · change A (x - (r.val x : X)) = y
      have hzero : A (r.val x : X) = 0 := (r.val x).property
      rw [map_sub, hx, hzero, sub_zero]
    · change r.val (x - (r.val x : X)) = 0
      rw [map_sub, r.property.2, sub_self]
  let L := frechetClosedGraphLift inl B hB hrange
  have hright (y : Y) : A (L.val y) = y := congrArg Prod.fst (L.property y)
  have hzero (y : Y) : r.val (L.val y) = 0 := congrArg Prod.snd (L.property y)
  refine ⟨L.val, hright, fun k y => hB (Prod.ext ?_ ?_)⟩
  · change A (L.val (inducedFamilyCompactAction p P σ k y)) =
      A (inducedFamilyCompactAction p S τ k (L.val y))
    rw [hright, hA, hright]
  · change r.val (L.val (inducedFamilyCompactAction p P σ k y)) =
      r.val (inducedFamilyCompactAction p S τ k (L.val y))
    rw [hzero]
    apply Subtype.ext
    have he := inducedFamilyCompactHaarRetraction_commutes p S hp τ hτ μ hS
      A.ker A.isClosed_ker hker k (L.val y)
    change (r.val (inducedFamilyCompactAction p S τ k (L.val y)) : X) =
      inducedFamilyCompactAction p S τ k (r.val (L.val y) : X) at he
    rw [he, hzero, Submodule.coe_zero, map_zero]

/-- The continuous linear section of a compact-equivariant surjection. -/
def inducedFamilyCompactRightInverse (A : X →L[ℂ] Y)
    (hA : ∀ (k : K) (x : X), A (inducedFamilyCompactAction p S τ k x) =
      inducedFamilyCompactAction p P σ k (A x)) (hSurj : Surjective A) :
    {L : Y →L[ℂ] X // RightInverse L A} :=
  let L := inducedFamilyCompactEquivariantRightInverse p hp S P hS τ hτ σ hσ μ A hA hSurj
  ⟨L.val, L.property.1⟩

end Langlands.Archimedean
