import Langlands.GroupScheme.LocalUnramifiedOpenLevel
import Langlands.GroupScheme.IntegralModel.CongruenceNeighborhoodBasisProof
import Langlands.GroupScheme.IntegralModel.IntegralPointDescent
import Langlands.GroupScheme.IntegralModel.BaseChangePoints
import Langlands.GroupScheme.IntegralModel.UnramifiedModelDescent

/-! # Points over the integers of a finite unramified level -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.LocalGalois.Separable Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.GroupScheme.LocalUnramified

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (U : OpenNormalSubgroup (inertiaFixedField F ≃ₐ[F] inertiaFixedField F))
  {G : GroupScheme (Spec (CommRingCat.of F))}
  (M : IntegralModel 𝒪[F] F G)

local notation "K" => inertiaFixedField F

private instance levelPointsModelAffine : IsAffine M.group.X.left :=
  isAffine_of_isAffineHom M.group.X.hom
local notation "Γ" => (inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
local notation "B" => integers F (openLevel F U)

/-- The generic coordinates, for the model `M`, of a point over the maximal unramified
extension. -/
def modelCoord (x : rationalPoints (baseChanged F K G)) (a : AffineCoordinateRing 𝒪[F] M.group.X) :
    K :=
  G.affinePointEvaluation (CommAlgCat.of F K) (baseChangeCoeffEquiv F K G x) (M.genericCoordinate a)

/-- A point over `K` is determined by its generic coordinates for `M`. -/
theorem eq_of_modelCoord_eq {x y : rationalPoints (baseChanged F K G)}
    (h : ∀ a, modelCoord F M x a = modelCoord F M y a) : x = y := by
  apply (baseChangeCoeffEquiv F K G).injective
  apply (M.genericModelPointEquiv K).injective
  apply (affineSchemePointEquiv 𝒪[F] M.group.X K).injective
  apply AlgPoint.ext
  intro a
  rw [IntegralModel.genericModelPointEquiv_evaluation, IntegralModel.genericModelPointEquiv_evaluation]
  exact h a

/-- Points of `M` with values in the integers of the level, as points over `K`. -/
def levelPoint : M.group.affinePoints (CommAlgCat.of 𝒪[F] B) →* rationalPoints (baseChanged F K G) :=
  ((baseChangeCoeffEquiv F K G).symm.toMonoidHom.comp (M.modelPointEquiv K).symm.toMonoidHom).comp
    (M.group.affinePointMap (CommAlgCat.ofHom (openLevelEmbedding F U)))

theorem modelCoord_levelPoint (y : M.group.affinePoints (CommAlgCat.of 𝒪[F] B))
    (a : AffineCoordinateRing 𝒪[F] M.group.X) :
    modelCoord F M (levelPoint F U M y) a =
      openLevelEmbedding F U (M.group.affinePointEvaluation _ y a) := by
  simp only [modelCoord, levelPoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  rw [← IntegralModel.genericModelPointEquiv_evaluation,
    ← IntegralModel.modelPointEquiv_eq_genericModelPointEquiv, MulEquiv.apply_symm_apply]
  have h1 := affineSchemePointEquiv_evaluation M.group (CommAlgCat.of 𝒪[F] K)
    (M.group.affinePointMap (CommAlgCat.ofHom (openLevelEmbedding F U)) y) a
  rw [affinePointEvaluation_map] at h1
  exact h1

theorem modelCoord_rationalConjugate (σ : Γ) (x : rationalPoints (baseChanged F K G))
    (a : AffineCoordinateRing 𝒪[F] M.group.X) :
    modelCoord F M (rationalConjugate F K G σ x) a = σ (modelCoord F M x a) := by
  simp only [modelCoord]
  rw [baseChangeCoeffEquiv_rationalConjugate]
  exact affinePointEvaluation_map G _ _ _

theorem levelPoint_injective : Function.Injective (levelPoint F U M) := by
  intro y₁ y₂ h
  apply M.group.affinePointEvaluation_injective
  funext a
  apply openLevelEmbedding_injective F U
  rw [← modelCoord_levelPoint, ← modelCoord_levelPoint, h]

theorem levelPoint_action (σ : Γ) (y : M.group.affinePoints (CommAlgCat.of 𝒪[F] B)) :
    levelPoint F U M (GaloisRingCover.conjugate M.group
        (openLevelAction F U (σ : Γ ⧸ (U : Subgroup Γ))) y) =
      rationalConjugate F K G σ (levelPoint F U M y) := by
  apply eq_of_modelCoord_eq F M
  intro a
  rw [modelCoord_rationalConjugate, modelCoord_levelPoint, modelCoord_levelPoint,
    GaloisRingCover.conjugate, affinePointEvaluation_map]
  exact openLevelEmbedding_action F U σ _

theorem mem_range_levelPoint_iff (x : rationalPoints (baseChanged F K G)) :
    x ∈ Set.range (levelPoint F U M) ↔
      ∀ a, modelCoord F M x a ∈ Set.range (openLevelEmbedding F U) := by
  constructor
  · rintro ⟨y, rfl⟩ a
    exact ⟨_, (modelCoord_levelPoint F U M y a).symm⟩
  · intro h
    let p := M.modelPointEquiv K (baseChangeCoeffEquiv F K G x)
    have hp : ∀ a, affineSchemePointEquiv 𝒪[F] M.group.X K p a ∈ (openLevelEmbedding F U).range := by
      intro a
      have : affineSchemePointEquiv 𝒪[F] M.group.X K p a = modelCoord F M x a := by
        simp only [p]
        rw [IntegralModel.modelPointEquiv_eq_genericModelPointEquiv]
        exact M.genericModelPointEquiv_evaluation K (baseChangeCoeffEquiv F K G x) a
      rw [this]
      obtain ⟨z, hz⟩ := h a
      exact ⟨z, hz⟩
    let y : M.group.affinePoints (CommAlgCat.of 𝒪[F] B) :=
      IntegralModel.affinePointLift M.group.X (openLevelEmbedding F U)
        (openLevelEmbedding_injective F U) p hp
    refine ⟨y, ?_⟩
    have hy : M.group.affinePointMap (CommAlgCat.ofHom (openLevelEmbedding F U)) y = p :=
      IntegralModel.affinePointLift_changeRing _ _ _ _ _
    simp only [levelPoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [hy]
    simp only [p, MulEquiv.symm_apply_apply]

theorem mem_baseChangeUnramified_integralPoints_iff' (x : rationalPoints (baseChanged F K G)) :
    x ∈ M.baseChangeUnramified.integralPoints ↔ ∀ a, IsIntegral 𝒪[F] (modelCoord F M x a) := by
  have h := M.mem_baseChangeUnramified_integralPoints_iff (baseChangeCoeffEquiv F K G x)
  rw [MulEquiv.symm_apply_apply] at h
  exact h

/-- A point over `K` comes from the integers of the level exactly when it is an integral point of
the unramified base change of `M` fixed by `U`. -/
theorem mem_range_levelPoint_iff_fixed (x : rationalPoints (baseChanged F K G)) :
    x ∈ Set.range (levelPoint F U M) ↔
      x ∈ M.baseChangeUnramified.integralPoints ∧ ∀ σ ∈ U, rationalConjugate F K G σ x = x := by
  rw [mem_range_levelPoint_iff, mem_baseChangeUnramified_integralPoints_iff']
  constructor
  · intro h
    refine ⟨fun a => ((mem_range_openLevelEmbedding_iff F U _).mp (h a)).1, fun σ hσ => ?_⟩
    apply eq_of_modelCoord_eq F M
    intro a
    rw [modelCoord_rationalConjugate]
    exact ((mem_range_openLevelEmbedding_iff F U _).mp (h a)).2 σ hσ
  · rintro ⟨hint, hfix⟩ a
    refine (mem_range_openLevelEmbedding_iff F U _).mpr ⟨hint a, fun σ hσ => ?_⟩
    rw [← modelCoord_rationalConjugate, hfix σ hσ]

section Congruence

local instance levelPointsIntegerScalarTower :
    IsScalarTower 𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

/-- Two points agree after a change of coefficients exactly when their coordinates do. -/
private theorem changeRing_eq_iff {C S T : Type u} [CommRing C] [CommRing S] [CommRing T]
    [Algebra C S] [Algebra C T] (X : Over (Spec (CommRingCat.of C))) [IsAffine X.left]
    (f : S →ₐ[C] T) (p₁ p₂ : RingPoint C X S) :
    p₁.changeRing f = p₂.changeRing f ↔
      ∀ a, f (affineSchemePointEquiv C X S p₁ a) = f (affineSchemePointEquiv C X S p₂ a) := by
  constructor
  · intro h a
    have := congrArg (fun p => affineSchemePointEquiv C X T p a) h
    simp only [affineSchemePointEquiv_changeRing, AlgPoint.mapCoefficients_apply] at this
    exact this
  · intro h
    apply (affineSchemePointEquiv C X T).injective
    rw [affineSchemePointEquiv_changeRing, affineSchemePointEquiv_changeRing]
    apply AlgPoint.ext
    intro a
    simp only [AlgPoint.mapCoefficients_apply]
    exact h a

/-- The original-model coordinates of a section of the unramified base change. -/
abbrev sectionCoord (s : M.baseChangeUnramified.integralSections)
    (a : AffineCoordinateRing 𝒪[F] M.group.X) : fixedFieldIntegers F :=
  affineSchemePointEquiv 𝒪[F] M.group.X (fixedFieldIntegers F)
    (M.baseChangeSectionsEquiv (fixedFieldIntegers F) K s) a

set_option maxHeartbeats 800000 in
/-- Original-model coordinates of a section of the unramified base change. -/
theorem sectionCoord_coe (s : M.baseChangeUnramified.integralSections)
    (a : AffineCoordinateRing 𝒪[F] M.group.X) :
    (sectionCoord F M s a : K) = modelCoord F M (M.baseChangeUnramified.integralPointMap s) a := by
  have h := M.genericModelPointEquiv_coefficientPointMap (fixedFieldIntegers F) K s
  have h2 := congrArg (fun p => affineSchemePointEquiv 𝒪[F] M.group.X K p a) h
  simp only [affineSchemePointEquiv_changeRing, AlgPoint.mapCoefficients_apply] at h2
  have h3 := M.genericModelPointEquiv_evaluation K
    (IntegralModel.coefficientPointMap F K (M.baseChange (fixedFieldIntegers F) K) s) a
  exact h2.symm.trans h3

set_option maxHeartbeats 800000 in
/-- Congruence of sections of the unramified base change in original-model coordinates. -/
theorem baseChangeUnramified_reductionAt_eq_iff (n : ℕ+)
    (s₁ s₂ : M.baseChangeUnramified.integralSections) :
    M.baseChangeUnramified.reductionAt n s₁ = M.baseChangeUnramified.reductionAt n s₂ ↔
      ∀ a, sectionCoord F M s₁ a - sectionCoord F M s₂ a ∈
        maximalIdeal (fixedFieldIntegers F) ^ (n : ℕ) := by
  have : IsAffine M.baseChangeUnramified.group.X.left :=
    isAffine_of_isAffineHom M.baseChangeUnramified.group.X.hom
  let q := Ideal.Quotient.mkₐ (fixedFieldIntegers F)
    (maximalIdeal (fixedFieldIntegers F) ^ (n : ℕ))
  let e := ringPointBaseChangeEquiv 𝒪[F] (fixedFieldIntegers F) (fixedFieldIntegers F) M.group.X
  let e' := ringPointBaseChangeEquiv 𝒪[F] (fixedFieldIntegers F)
    (fixedFieldIntegers F ⧸ maximalIdeal (fixedFieldIntegers F) ^ (n : ℕ)) M.group.X
  have hP : ∀ s : M.baseChangeUnramified.integralSections,
      rationalPointEquiv _ M.baseChangeUnramified.group.X s =
        e (M.baseChangeSectionsEquiv (fixedFieldIntegers F) K s) := by
    intro s
    exact (e.apply_symm_apply _).symm
  rw [IntegralModel.reductionAt_eq_iff_integralCoordinates]
  have h1 : (∀ a, M.baseChangeUnramified.integralCoordinateAlgHom s₁ a -
        M.baseChangeUnramified.integralCoordinateAlgHom s₂ a ∈
        maximalIdeal (fixedFieldIntegers F) ^ (n : ℕ)) ↔
      (rationalPointEquiv _ M.baseChangeUnramified.group.X s₁).changeRing q =
        (rationalPointEquiv _ M.baseChangeUnramified.group.X s₂).changeRing q := by
    rw [changeRing_eq_iff]
    exact forall_congr' fun a => (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).symm
  have h2 : (∀ a, sectionCoord F M s₁ a - sectionCoord F M s₂ a ∈
        maximalIdeal (fixedFieldIntegers F) ^ (n : ℕ)) ↔
      (M.baseChangeSectionsEquiv (fixedFieldIntegers F) K s₁).changeRing
          (q.restrictScalars 𝒪[F]) =
        (M.baseChangeSectionsEquiv (fixedFieldIntegers F) K s₂).changeRing
          (q.restrictScalars 𝒪[F]) := by
    rw [changeRing_eq_iff]
    exact forall_congr' fun a => (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).symm
  rw [h1, h2, hP, hP, ← ringPointBaseChangeEquiv_changeRing,
    ← ringPointBaseChangeEquiv_changeRing]
  exact e'.injective.eq_iff

set_option maxHeartbeats 800000 in
/-- **Congruence subgroups of the unramified base change on level points.** For points `y₁, y₂`
of `M` with values in the integers `B` of the level, the quotient of their images lies in the
`n`-th congruence subgroup of the unramified base change of `M` exactly when `y₁` and `y₂` agree
modulo the `n`-th power of the maximal ideal of `B`. -/
theorem levelPoint_mul_inv_mem_congruenceSubgroupAt_iff (n : ℕ+)
    (y₁ y₂ : M.group.affinePoints (CommAlgCat.of 𝒪[F] B)) :
    levelPoint F U M y₁ * (levelPoint F U M y₂)⁻¹ ∈
        M.baseChangeUnramified.congruenceSubgroupAt n ↔
      ResidueCocycle.powReduction M.group (maximalIdeal B) n y₁ =
        ResidueCocycle.powReduction M.group (maximalIdeal B) n y₂ := by
  let N := M.baseChangeUnramified
  obtain ⟨s₁, hs₁⟩ := (N.mem_integralPoints _).mp
    ((mem_range_levelPoint_iff_fixed F U M _).mp ⟨y₁, rfl⟩).1
  obtain ⟨s₂, hs₂⟩ := (N.mem_integralPoints _).mp
    ((mem_range_levelPoint_iff_fixed F U M _).mp ⟨y₂, rfl⟩).1
  have key : ∀ (s : N.integralSections) (y : M.group.affinePoints (CommAlgCat.of 𝒪[F] B)),
      N.integralPointMap s = levelPoint F U M y → ∀ a,
        sectionCoord F M s a = openLevelIntegerMap F U (M.group.affinePointEvaluation _ y a) := by
    intro s y h a
    apply Subtype.ext
    rw [sectionCoord_coe, h, modelCoord_levelPoint]
    rfl
  rw [ResidueCocycle.powReduction_eq_iff, IntegralModel.mem_congruenceSubgroupAt]
  constructor
  · rintro ⟨s, hs, hsx⟩
    have hs' : s = s₁ * s₂⁻¹ :=
      N.integralPointMap_injective (by rw [hsx, map_mul, map_inv, hs₁, hs₂])
    rw [hs', map_mul, map_inv, mul_inv_eq_one, baseChangeUnramified_reductionAt_eq_iff] at hs
    intro a
    rw [← mem_maximalIdeal_pow_iff, (openLevelIntegerMap F U).map_sub, ← key s₁ y₁ hs₁,
      ← key s₂ y₂ hs₂]
    exact hs a
  · intro h
    refine ⟨s₁ * s₂⁻¹, ?_, by rw [map_mul, map_inv, hs₁, hs₂]⟩
    rw [map_mul, map_inv, mul_inv_eq_one, baseChangeUnramified_reductionAt_eq_iff]
    intro a
    rw [key s₁ y₁ hs₁, key s₂ y₂ hs₂, ← (openLevelIntegerMap F U).map_sub,
      mem_maximalIdeal_pow_iff]
    exact h a

end Congruence

end Langlands.GroupScheme.LocalUnramified
