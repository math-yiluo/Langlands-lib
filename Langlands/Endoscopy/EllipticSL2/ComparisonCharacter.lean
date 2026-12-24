import Langlands.Endoscopy.EllipticSL2.ComparisonMeasure
import Langlands.Endoscopy.Cover.EndoscopicSL2DescentProof

/-! # Dual character comparison for the elliptic torus of SL₂ -/

noncomputable section

namespace Langlands.Endoscopy.EllipticSL2

open Cover Cover.EndoscopicSL2

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact
attribute [local instance high] torusTopology

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
  {d : F} [Fact (¬ IsSquare d)] (hl : LocalClasses d) (ρ : (Extension d)ˣ →ₜ* ℂˣ)

omit [ProperSpace F] in
theorem genuineCharacter_mem (ξ : GenuineCharacter (coverExtension hl).inl) :
    (fun p => (ξ.val p : ℂ)) ∈ genuineSpace d := by
  apply (genuineCharacter_iff ξ.val.toMonoidHom).mpr
  intro u
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp
    (show rootKernel d u ∈ (coverExtension hl).inl.range by
      rw [GroupExtension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
      exact rootProjection_kernel u)
  change (ξ.val (rootKernel d u) : ℂ) = _
  rw [← liftSign_kernel hl u, ← ha, ξ.property]
  exact congrArg Units.val (sign_inclusion hl a).symm

/-- Restriction to the section is inverse to extension by the genuine sign. -/
def genuineCharacterEquiv : (Torus d →ₜ* ℂˣ) ≃ GenuineCharacter (coverExtension hl).inl where
  toFun θ := ⟨⟨(genuineCharacters hl θ.toMonoidHom).val,
    (θ.continuous.comp (rootProjection_continuous d)).mul (liftSign_continuous hl)⟩, by
      intro a
      change θ (rootProjection d (coverInclusion hl a)) * liftSign hl (coverInclusion hl a) = a.val
      rw [projection_inclusion, map_one, one_mul, sign_inclusion]⟩
  invFun ξ := ⟨ξ.val.toMonoidHom.comp (rootSection d), ξ.val.continuous.comp (rootSection_continuous d)⟩
  left_inv θ := by
    apply DFunLike.ext
    intro z
    change θ (rootProjection d (rootSection d z)) * liftSign hl (rootSection d z) = θ z
    rw [rootProjection_section, liftSign_section, mul_one]
  right_inv ξ := by
    apply Subtype.ext
    apply DFunLike.ext
    intro p
    apply Units.ext
    exact (genuine_eval hl (genuineCharacter_mem hl ξ) p).symm

theorem genuineCharacterEquiv_apply (θ : Torus d →ₜ* ℂˣ) (p : rootCover d) :
    (genuineCharacterEquiv hl θ).val p = θ (rootProjection d p) * liftSign hl p := rfl

/-- The scalar character of the representation is the inverse of the twist on tests. -/
def auxiliaryDual (θ : Torus d →ₜ* ℂˣ) :
    CharacterOver (scalarUnits d) (lambdaOne ρ.toMonoidHom) :=
  ⟨⟨θ.toMonoidHom.comp (hilbertMap d) / ρ.toMonoidHom,
    (θ.continuous.comp (hilbertMap_continuous d)).div' ρ.continuous⟩, by
      intro u
      change θ (hilbertMap d (scalarUnits d u)) / ρ (scalarUnits d u) = (ρ (scalarUnits d u))⁻¹
      rw [hilbertMap_scalarUnits, map_one, one_div]⟩

omit [CharZero F] in
theorem auxiliaryDual_apply (θ : Torus d →ₜ* ℂˣ) (y : (Extension d)ˣ) :
    (auxiliaryDual ρ θ).val y = θ (hilbertMap d y) / ρ y := rfl

theorem auxiliaryDual_bijective : Function.Bijective (auxiliaryDual ρ) := by
  constructor
  · intro θ θ' he
    apply DFunLike.ext
    intro z
    obtain ⟨y,rfl⟩ := hilbertMap_surjective z
    have h := congrArg
      (fun η : CharacterOver (scalarUnits d) (lambdaOne ρ.toMonoidHom) => η.val y) he
    change (auxiliaryDual ρ θ).val y = (auxiliaryDual ρ θ').val y at h
    rw [auxiliaryDual_apply, auxiliaryDual_apply, div_eq_mul_inv, div_eq_mul_inv] at h
    exact mul_right_cancel h
  · intro η
    let ν := η.val.toMonoidHom * ρ.toMonoidHom
    have hν : (hilbertMap d).ker ≤ ν.ker := by
      rw [hilbertMap_ker]
      rintro _ ⟨u,rfl⟩
      change η.val (scalarUnits d u) * ρ (scalarUnits d u) = 1
      rw [η.property]
      exact inv_mul_cancel _
    let θ := (QuotientGroup.lift _ ν hν).comp (hilbertQuotient d).symm.toMulEquiv.toMonoidHom
    have he (y : (Extension d)ˣ) : θ (hilbertMap d y) = η.val y * ρ y := by
      change QuotientGroup.lift _ ν hν ((hilbertQuotient d).symm (hilbertMap d y)) = _
      rw [← hilbertQuotient_mk, ContinuousMulEquiv.symm_apply_apply]
      rfl
    have hc : Continuous θ := by
      rw [(hilbertMap_isQuotientMap d).continuous_iff]
      exact (η.val.continuous.mul ρ.continuous).congr (fun y => (he y).symm)
    refine ⟨⟨θ, hc⟩, Subtype.ext (DFunLike.ext _ _ fun y => ?_)⟩
    change θ (hilbertMap d y) / ρ y = η.val y
    rw [he, mul_div_cancel_right]

/-- Comparison of continuous genuine characters with continuous auxiliary
characters having the required scalar restriction. -/
def characterComparison : GenuineCharacter (coverExtension hl).inl ≃
    CharacterOver (scalarUnits d) (lambdaOne ρ.toMonoidHom) :=
  (genuineCharacterEquiv hl).symm.trans (Equiv.ofBijective _ (auxiliaryDual_bijective ρ))

theorem characterComparison_apply (ξ : GenuineCharacter (coverExtension hl).inl)
    (p : auxiliaryPullback d) :
    (characterComparison hl ρ ξ).val p.val.1 * auxiliaryMu ρ.toMonoidHom hl p = ξ.val p.val.2 := by
  change ξ.val (rootSection d (hilbertMap d p.val.1)) / ρ p.val.1 *
    (liftSign hl p.val.2 * ρ p.val.1) = _
  rw [show hilbertMap d p.val.1 = rootProjection d p.val.2 from p.property,
    mul_comm (liftSign hl _), ← mul_assoc, div_mul_cancel]
  apply Units.ext
  exact (genuine_eval hl (genuineCharacter_mem hl ξ) p.val.2).symm

theorem eq_characterComparison_iff (ξ : GenuineCharacter (coverExtension hl).inl)
    (η : CharacterOver (scalarUnits d) (lambdaOne ρ.toMonoidHom)) :
    η = characterComparison hl ρ ξ ↔
      ∀ p : auxiliaryPullback d, η.val p.val.1 * auxiliaryMu ρ.toMonoidHom hl p = ξ.val p.val.2 := by
  refine ⟨fun h => h.symm ▸ characterComparison_apply hl ρ ξ, fun h => ?_⟩
  apply Subtype.ext
  apply DFunLike.ext
  intro y
  exact mul_right_cancel ((h (auxiliarySection d y)).trans
    (characterComparison_apply hl ρ ξ (auxiliarySection d y)).symm)

theorem comparison_product (ξ : GenuineCharacter (coverExtension hl).inl)
    (f : genuineSpace d) (p : auxiliaryPullback d) :
    (auxiliaryComparison ρ.toMonoidHom hl f).val p.val.1 *
      ((characterComparison hl ρ ξ).val p.val.1 : ℂ) = f.val p.val.2 * (ξ.val p.val.2 : ℂ) := by
  rw [auxiliaryComparison_apply, ← characterComparison_apply hl ρ ξ p, Units.val_mul]
  ring

end Langlands.Endoscopy.EllipticSL2
