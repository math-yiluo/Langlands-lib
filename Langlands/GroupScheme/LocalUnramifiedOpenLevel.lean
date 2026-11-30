import Langlands.GroupScheme.LocalUnramifiedTwistDescent
import Langlands.GroupScheme.ResidueGaloisCocycle
import Langlands.GaloisCohomology.Field.OpenSubgroup
import Langlands.Geometry.FormalGroup.CompletedUnramifiedCoefficients
import Langlands.AlgebraicGeometry.AlgebraicSpace.UnramifiedHenselExtension

/-! # The finite unramified level of an open normal subgroup -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open IsLocalRing
open scoped ValuativeRel
open Langlands.LocalGalois.Separable

namespace Langlands.GroupScheme.LocalUnramified

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (U : OpenNormalSubgroup (inertiaFixedField F ≃ₐ[F] inertiaFixedField F))

/-- The fixed field of an open normal subgroup of `Gal(K/F)`, for `K` the maximal unramified
extension, as an intermediate field of the separable closure. -/
abbrev openLevel : IntermediateField F (SeparableClosure F) :=
  IntermediateField.lift
    (IntermediateField.fixedField (U : Subgroup (inertiaFixedField F ≃ₐ[F] inertiaFixedField F)))

theorem openLevel_le : openLevel F U ≤ inertiaFixedField F := IntermediateField.lift_le _

instance : FiniteDimensional F (openLevel F U) :=
  (IntermediateField.liftAlgEquiv _).toLinearEquiv.finiteDimensional

instance : IsGalois F (openLevel F U) :=
  IsGalois.of_algEquiv (IntermediateField.liftAlgEquiv _)

/-- The level, as an algebra under the maximal unramified extension. -/
abbrev openLevelAlgebra : Algebra (openLevel F U) (inertiaFixedField F) :=
  (IntermediateField.inclusion (openLevel_le F U)).toAlgebra

section Restriction

attribute [local instance] openLevelAlgebra

local instance openLevel_isScalarTower : IsScalarTower F (openLevel F U) (inertiaFixedField F) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- Restriction of automorphisms of `K` to the level. -/
abbrev openLevelRes : (inertiaFixedField F ≃ₐ[F] inertiaFixedField F) →*
    (openLevel F U ≃ₐ[F] openLevel F U) :=
  AlgEquiv.restrictNormalHom (openLevel F U)

theorem openLevelRes_apply (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
    (x : openLevel F U) :
    IntermediateField.inclusion (openLevel_le F U) (openLevelRes F U σ x) =
      σ (IntermediateField.inclusion (openLevel_le F U) x) :=
  AlgEquiv.restrictNormal_commutes σ (openLevel F U) x

theorem openLevelRes_surjective : Function.Surjective (openLevelRes F U) :=
  AlgEquiv.restrictNormalHom_surjective (inertiaFixedField F)

theorem mem_openLevel_iff (y : inertiaFixedField F) :
    (y : SeparableClosure F) ∈ openLevel F U ↔
      y ∈ IntermediateField.fixedField
        (U : Subgroup (inertiaFixedField F ≃ₐ[F] inertiaFixedField F)) :=
  IntermediateField.mem_lift y

theorem openLevelRes_eq_one_iff (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F) :
    openLevelRes F U σ = 1 ↔ σ ∈ U := by
  constructor
  · intro hσ
    have hfix : σ ∈ (IntermediateField.fixedField
        (U : Subgroup (inertiaFixedField F ≃ₐ[F] inertiaFixedField F))).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      have hyE := (mem_openLevel_iff F U y).mpr hy
      have h := openLevelRes_apply F U σ ⟨_, hyE⟩
      rw [hσ, AlgEquiv.one_apply] at h
      have h1 : IntermediateField.inclusion (openLevel_le F U) ⟨_, hyE⟩ = y := Subtype.ext rfl
      rw [h1] at h
      exact h.symm
    rw [Langlands.GaloisCohomology.fixingSubgroup_fixedField_openNormalSubgroup] at hfix
    exact hfix
  · intro hσ
    refine AlgEquiv.ext fun x => ?_
    apply IntermediateField.inclusion_injective (openLevel_le F U)
    rw [openLevelRes_apply, AlgEquiv.one_apply]
    have hx : IntermediateField.inclusion (openLevel_le F U) x ∈ IntermediateField.fixedField
        (U : Subgroup (inertiaFixedField F ≃ₐ[F] inertiaFixedField F)) :=
      (mem_openLevel_iff F U _).mp x.property
    exact hx ⟨σ, hσ⟩

end Restriction

local notation "Γ" => (inertiaFixedField F ≃ₐ[F] inertiaFixedField F)

/-- The quotient by `U` maps isomorphically onto the Galois group of the level. -/
def openLevelQuotientHom : Γ ⧸ (U : Subgroup Γ) →* (openLevel F U ≃ₐ[F] openLevel F U) :=
  QuotientGroup.lift (U : Subgroup Γ) (openLevelRes F U)
    fun σ hσ => (openLevelRes_eq_one_iff F U σ).mpr hσ

@[simp] theorem openLevelQuotientHom_mk (σ : Γ) :
    openLevelQuotientHom F U (σ : Γ ⧸ (U : Subgroup Γ)) = openLevelRes F U σ := rfl

theorem openLevelQuotientHom_bijective : Function.Bijective (openLevelQuotientHom F U) := by
  constructor
  · refine (injective_iff_map_eq_one _).mpr fun q hq => ?_
    induction q using QuotientGroup.induction_on with
    | H σ =>
      rw [openLevelQuotientHom_mk, openLevelRes_eq_one_iff] at hq
      exact (QuotientGroup.eq_one_iff σ).mpr hq
  · intro g
    obtain ⟨σ, rfl⟩ := openLevelRes_surjective F U g
    exact ⟨σ, rfl⟩

instance : Finite (Γ ⧸ (U : Subgroup Γ)) :=
  Finite.of_injective _ (openLevelQuotientHom_bijective F U).1

theorem natCard_quotient :
    Nat.card (Γ ⧸ (U : Subgroup Γ)) = Nat.card (openLevel F U ≃ₐ[F] openLevel F U) :=
  Nat.card_congr (Equiv.ofBijective _ (openLevelQuotientHom_bijective F U))

/-- The action of `Γ / U` on the integers of the level. -/
def openLevelAction : Γ ⧸ (U : Subgroup Γ) →*
    (integers F (openLevel F U) ≃ₐ[𝒪[F]] integers F (openLevel F U)) where
  toFun q := galoisAction F (openLevel F U) (openLevelQuotientHom F U q)
  map_one' := by rw [map_one, map_one]
  map_mul' q q' := by rw [map_mul, map_mul]

theorem openLevelAction_mk (σ : Γ) :
    openLevelAction F U (σ : Γ ⧸ (U : Subgroup Γ)) =
      galoisAction F (openLevel F U) (openLevelRes F U σ) := rfl

/-- The integers of the level inside the maximal unramified extension. -/
def openLevelEmbedding : integers F (openLevel F U) →ₐ[𝒪[F]] inertiaFixedField F :=
  ((IntermediateField.inclusion (openLevel_le F U)).restrictScalars 𝒪[F]).comp
    (integers F (openLevel F U)).val

theorem openLevelEmbedding_apply (z : integers F (openLevel F U)) :
    openLevelEmbedding F U z = IntermediateField.inclusion (openLevel_le F U) (z : openLevel F U) :=
  rfl

theorem openLevelEmbedding_injective : Function.Injective (openLevelEmbedding F U) := by
  intro z w h
  exact Subtype.val_injective (IntermediateField.inclusion_injective (openLevel_le F U) h)

theorem openLevelEmbedding_action (σ : Γ) (z : integers F (openLevel F U)) :
    openLevelEmbedding F U (openLevelAction F U (σ : Γ ⧸ (U : Subgroup Γ)) z) =
      σ (openLevelEmbedding F U z) := by
  rw [openLevelEmbedding_apply, openLevelEmbedding_apply, ← openLevelRes_apply]
  rw [openLevelAction_mk]
  congr 1
  exact coe_galoisAction_apply F (openLevel F U) (openLevelRes F U σ) z

theorem mem_range_openLevelEmbedding_iff (y : inertiaFixedField F) :
    y ∈ Set.range (openLevelEmbedding F U) ↔ IsIntegral 𝒪[F] y ∧ ∀ σ ∈ U, σ y = y := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z.property.map ((IntermediateField.inclusion (openLevel_le F U)).restrictScalars 𝒪[F]), fun σ hσ => ?_⟩
    · have h := openLevelEmbedding_action F U σ z
      rw [show ((σ : Γ ⧸ (U : Subgroup Γ))) = 1 from (QuotientGroup.eq_one_iff σ).mpr hσ,
        map_one, AlgEquiv.one_apply] at h
      exact h.symm
  · rintro ⟨hint, hfix⟩
    have hyE : (y : SeparableClosure F) ∈ openLevel F U :=
      (mem_openLevel_iff F U y).mpr fun σ => hfix σ σ.property
    let x : openLevel F U := ⟨y, hyE⟩
    have hx : IntermediateField.inclusion (openLevel_le F U) x = y := Subtype.ext rfl
    have hxint : IsIntegral 𝒪[F] x := by
      rw [← hx] at hint
      exact (isIntegral_algHom_iff
        ((IntermediateField.inclusion (openLevel_le F U)).restrictScalars 𝒪[F])
        (IntermediateField.inclusion_injective (openLevel_le F U))).mp hint
    exact ⟨⟨x, hxint⟩, hx⟩

section Unramified

local notation "B" => integers F (openLevel F U)

theorem isIntegral_openLevelEmbedding (z : B) : IsIntegral 𝒪[F] (openLevelEmbedding F U z) :=
  ((mem_range_openLevelEmbedding_iff F U _).mp ⟨z, rfl⟩).1

theorem openLevelEmbedding_mem (z : B) : openLevelEmbedding F U z ∈ fixedFieldIntegers F := by
  obtain ⟨w, hw⟩ := (IntegralModel.mem_range_fixedFieldIntegers_iff_isIntegral
    (openLevelEmbedding F U z)).mpr (isIntegral_openLevelEmbedding F U z)
  rw [← hw]
  exact w.property

/-- The integers of the level inside the integers of the maximal unramified extension. -/
def openLevelIntegerMap : B →+* fixedFieldIntegers F where
  toFun z := ⟨openLevelEmbedding F U z, openLevelEmbedding_mem F U z⟩
  map_one' := Subtype.ext (map_one (openLevelEmbedding F U))
  map_mul' a b := Subtype.ext (map_mul (openLevelEmbedding F U) a b)
  map_zero' := Subtype.ext (map_zero (openLevelEmbedding F U))
  map_add' a b := Subtype.ext ((openLevelEmbedding F U).toRingHom.map_add a b)

@[simp] theorem coe_openLevelIntegerMap (z : B) :
    (openLevelIntegerMap F U z : inertiaFixedField F) = openLevelEmbedding F U z := rfl

theorem openLevelIntegerMap_injective : Function.Injective (openLevelIntegerMap F U) :=
  fun _ _ h => openLevelEmbedding_injective F U (congrArg Subtype.val h)

theorem openLevelIntegerMap_algebraMap (r : 𝒪[F]) :
    openLevelIntegerMap F U (algebraMap 𝒪[F] B r) = algebraMap 𝒪[F] (fixedFieldIntegers F) r := by
  apply Subtype.ext
  rw [coe_openLevelIntegerMap, AlgHom.commutes]
  rfl

theorem fixed_algebraMap (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F) (r : 𝒪[F]) :
    σ (algebraMap 𝒪[F] (inertiaFixedField F) r) = algebraMap 𝒪[F] (inertiaFixedField F) r := by
  rw [IsScalarTower.algebraMap_apply 𝒪[F] F (inertiaFixedField F), AlgEquiv.commutes]

/-- An element of the integers of `K` fixed by `U` comes from the level. -/
theorem exists_openLevelIntegerMap_eq (w : fixedFieldIntegers F)
    (hw : ∀ σ ∈ U, σ (w : inertiaFixedField F) = w) :
    ∃ z : B, openLevelIntegerMap F U z = w := by
  obtain ⟨z, hz⟩ := (mem_range_openLevelEmbedding_iff F U (w : inertiaFixedField F)).mpr
    ⟨(IntegralModel.mem_range_fixedFieldIntegers_iff_isIntegral _).mp ⟨w, rfl⟩, hw⟩
  exact ⟨z, Subtype.ext hz⟩

theorem mem_span_pow_iff (ϖ : 𝒪[F]) (hϖ : ϖ ≠ 0) (z : B) (n : ℕ) :
    openLevelIntegerMap F U z ∈
        Ideal.span {algebraMap 𝒪[F] (fixedFieldIntegers F) ϖ ^ n} ↔
      z ∈ Ideal.span {algebraMap 𝒪[F] B ϖ ^ n} := by
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨w, hw⟩
    have hϖK : (algebraMap 𝒪[F] (inertiaFixedField F) ϖ) ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply 𝒪[F] F (inertiaFixedField F)]
      exact (map_ne_zero _).mpr (Subtype.coe_ne_coe.mpr hϖ)
    have hwK : openLevelEmbedding F U z =
        (algebraMap 𝒪[F] (inertiaFixedField F) ϖ) ^ n * (w : inertiaFixedField F) := by
      have := congrArg Subtype.val hw
      rw [coe_openLevelIntegerMap] at this
      rw [this]
      rfl
    obtain ⟨z', hz'⟩ := exists_openLevelIntegerMap_eq F U w fun σ hσ => by
      have hfix := (mem_range_openLevelEmbedding_iff F U _).mp ⟨z, rfl⟩
      have h1 := hfix.2 σ hσ
      rw [hwK, map_mul, map_pow, fixed_algebraMap] at h1
      exact mul_left_cancel₀ (pow_ne_zero n hϖK) h1
    refine ⟨z', openLevelIntegerMap_injective F U ?_⟩
    rw [map_mul, map_pow, openLevelIntegerMap_algebraMap, hz']
    exact hw
  · rintro ⟨w, rfl⟩
    exact ⟨openLevelIntegerMap F U w, by
      rw [map_mul, map_pow, openLevelIntegerMap_algebraMap]⟩

/-- A chosen uniformizer of `𝒪[F]`. -/
def uniformizer : 𝒪[F] := (IsDiscreteValuationRing.exists_irreducible 𝒪[F]).choose

theorem uniformizer_irreducible : Irreducible (uniformizer F) :=
  (IsDiscreteValuationRing.exists_irreducible 𝒪[F]).choose_spec

theorem maximalIdeal_eq_span_uniformizer :
    maximalIdeal 𝒪[F] = Ideal.span {uniformizer F} :=
  (uniformizer_irreducible F).maximalIdeal_eq

theorem maximalIdeal_openLevel_eq_span :
    maximalIdeal B = Ideal.span {algebraMap 𝒪[F] B (uniformizer F)} := by
  have hK := fixedFieldMaximalIdeal_eq_span F (uniformizer F) (maximalIdeal_eq_span_uniformizer F)
  have hϖ0 : uniformizer F ≠ 0 := (uniformizer_irreducible F).ne_zero
  apply le_antisymm
  · intro z hz
    have hzK : openLevelIntegerMap F U z ∈ maximalIdeal (fixedFieldIntegers F) := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      rintro ⟨u, hu⟩
      apply (mem_maximalIdeal z).mp hz
      obtain ⟨z', hz'⟩ := exists_openLevelIntegerMap_eq F U (↑u⁻¹ : fixedFieldIntegers F)
        fun σ hσ => by
          have hfix := ((mem_range_openLevelEmbedding_iff F U _).mp ⟨z, rfl⟩).2 σ hσ
          have hu1 : (u : fixedFieldIntegers F) * ↑u⁻¹ = 1 := u.mul_inv
          have hu2 : (openLevelEmbedding F U z) *
              ((↑u⁻¹ : fixedFieldIntegers F) : inertiaFixedField F) = 1 := by
            rw [← coe_openLevelIntegerMap, ← hu]
            exact congrArg Subtype.val hu1
          have hne : openLevelEmbedding F U z ≠ 0 := left_ne_zero_of_mul_eq_one hu2
          have h3 := congrArg σ hu2
          rw [map_mul, hfix, map_one, ← hu2] at h3
          exact mul_left_cancel₀ hne h3
      refine isUnit_iff_exists_inv.mpr ⟨z', openLevelIntegerMap_injective F U ?_⟩
      rw [map_mul, hz', ← hu, map_one]
      exact u.mul_inv
    rw [hK] at hzK
    have := (mem_span_pow_iff F U (uniformizer F) hϖ0 z 1).mp (by simpa using hzK)
    simpa using this
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_maximalIdeal,
      mem_nonunits_iff]
    intro hu
    have h1 := hu.map (openLevelIntegerMap F U)
    rw [openLevelIntegerMap_algebraMap] at h1
    have h2 : algebraMap 𝒪[F] (fixedFieldIntegers F) (uniformizer F) ∈
        maximalIdeal (fixedFieldIntegers F) := by
      rw [hK]
      exact Ideal.subset_span rfl
    exact (mem_maximalIdeal _).mp h2 h1

theorem maximalIdeal_openLevel_eq_map :
    maximalIdeal B = (maximalIdeal 𝒪[F]).map (algebraMap 𝒪[F] B) := by
  rw [maximalIdeal_eq_span_uniformizer, Ideal.map_span, Set.image_singleton,
    maximalIdeal_openLevel_eq_span]

theorem mem_maximalIdeal_pow_iff (z : B) (n : ℕ) :
    openLevelIntegerMap F U z ∈ maximalIdeal (fixedFieldIntegers F) ^ n ↔
      z ∈ maximalIdeal B ^ n := by
  rw [fixedFieldMaximalIdeal_eq_span F (uniformizer F) (maximalIdeal_eq_span_uniformizer F),
    maximalIdeal_openLevel_eq_span, Ideal.span_singleton_pow, Ideal.span_singleton_pow]
  exact mem_span_pow_iff F U (uniformizer F) (uniformizer_irreducible F).ne_zero z n

instance : IsLocalHom (algebraMap 𝒪[F] B) := by
  refine ((local_hom_TFAE (algebraMap 𝒪[F] B)).out 1 3).mpr ?_
  rw [← maximalIdeal_openLevel_eq_map]

instance : IsAdicComplete (maximalIdeal B) B := by
  let := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup (G := F)
  rw [maximalIdeal_openLevel_eq_map]
  exact Langlands.AlgebraicGeometry.AlgebraicSpace.UnramifiedHensel.isAdicComplete
    (Module.Free.chooseBasis 𝒪[F] B) (maximalIdeal 𝒪[F])

theorem natCard_quotient_eq_finrank :
    Nat.card (Γ ⧸ (U : Subgroup Γ)) = Module.finrank (ResidueField 𝒪[F]) (ResidueField B) := by
  rw [natCard_quotient, card_galois,
    ResidueCocycle.finrank_residueField_eq (maximalIdeal_openLevel_eq_map F U)]

theorem openLevelAction_faithful (q : Γ ⧸ (U : Subgroup Γ))
    (hq : ∀ x : B, residue B (openLevelAction F U q x) = residue B x) : q = 1 := by
  have h := galoisAction_faithful F (openLevel F U) (openLevel_le F U)
    (openLevelQuotientHom F U q) hq
  exact (openLevelQuotientHom_bijective F U).1 (h.trans (map_one _).symm)

instance : Finite (ResidueField B) :=
  ResidueField.finite_of_finite (R := 𝒪[F]) inferInstance

end Unramified

end Langlands.GroupScheme.LocalUnramified
