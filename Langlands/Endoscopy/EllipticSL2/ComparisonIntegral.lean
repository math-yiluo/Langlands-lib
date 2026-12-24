import Langlands.Endoscopy.EllipticSL2.ComparisonCharacter

/-! # Evaluation of corresponding characters on elliptic torus tests -/

noncomputable section

open MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2

open Cover Cover.EndoscopicSL2

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact
attribute [local instance high] torusTopology

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
  {d : F} [Fact (¬ IsSquare d)] (hl : LocalClasses d) (ρ : (Extension d)ˣ →ₜ* ℂˣ)

section Products

variable (A : auxiliarySpace ρ.toMonoidHom)
  (η : CharacterOver (scalarUnits d) (lambdaOne ρ.toMonoidHom))

omit [ProperSpace F] [CharZero F] [Fact (¬ IsSquare d)] in
theorem auxiliaryCharacterProduct_scalar (y : (Extension d)ˣ) (u : Fˣ) :
    A.val (y * scalarUnits d u) * (η.val (y * scalarUnits d u) : ℂ) = A.val y * (η.val y : ℂ) := by
  rw [(auxiliarySpace_iff _ _).mp A.property, map_mul, η.property, Units.val_mul]
  change A.val y * (ρ (scalarUnits d u) : ℂ) *
    ((η.val y : ℂ) * ((ρ (scalarUnits d u))⁻¹ : ℂˣ).val) = _
  rw [mul_mul_mul_comm, Units.mul_inv, mul_one]

/-- The auxiliary test times its character, descended to the quotient by scalars. -/
def auxiliaryCharacterProduct (q : auxiliaryQuotient d) : ℂ :=
  q.liftOn' (fun y => A.val y * (η.val y : ℂ)) (by
    intro x y h
    rw [QuotientGroup.leftRel_apply, hilbertMap_ker] at h
    obtain ⟨u,hu⟩ := h
    rw [← auxiliaryCharacterProduct_scalar ρ A η x u, hu, mul_inv_cancel_left])

omit [ProperSpace F] [Fact (¬ IsSquare d)] in
@[simp]
theorem auxiliaryCharacterProduct_mk (y : (Extension d)ˣ) :
    auxiliaryCharacterProduct ρ A η (QuotientGroup.mk y) = A.val y * (η.val y : ℂ) := rfl

omit [ProperSpace F] [Fact (¬ IsSquare d)] in
theorem auxiliaryCharacterProduct_continuous (hA : Continuous A.val) :
    Continuous (auxiliaryCharacterProduct ρ A η) := by
  rw [(QuotientGroup.isQuotientMap_mk (hilbertMap d).ker).continuous_iff]
  exact hA.mul (Units.continuous_val.comp η.val.continuous)

variable (f : genuineSpace d) (ξ : GenuineCharacter (coverExtension hl).inl)

omit [ProperSpace F] in
/-- Both signs cancel, so evaluation on the section gives the product on every lift. -/
theorem genuineCharacterProduct_section (p : rootCover d) :
    f.val p * (ξ.val p : ℂ) =
      f.val (rootSection d (rootProjection d p)) *
        (ξ.val (rootSection d (rootProjection d p)) : ℂ) := by
  rw [genuine_eval hl f.property p, genuine_eval hl (genuineCharacter_mem hl ξ) p,
    mul_mul_mul_comm, ← sq, liftSign_sq, mul_one]

theorem auxiliaryCharacterProduct_comparison (q : auxiliaryQuotient d) :
    auxiliaryCharacterProduct ρ (auxiliaryComparison ρ.toMonoidHom hl f)
        (characterComparison hl ρ ξ) q =
      f.val (rootSection d (hilbertQuotient d q)) *
        (ξ.val (rootSection d (hilbertQuotient d q)) : ℂ) := by
  induction q using QuotientGroup.induction_on with
  | _ y => exact comparison_product hl ρ ξ f (auxiliarySection d y)

end Products

variable [MeasurableSpace (Torus d)] [BorelSpace (Torus d)] (dt : Measure (Torus d))
  [MeasurableSpace (rootCover d)] [BorelSpace (rootCover d)]
  [MeasurableSpace (auxiliaryQuotient d)] [BorelSpace (auxiliaryQuotient d)]
  (f : genuineSpace d) (ξ : GenuineCharacter (coverExtension hl).inl)

omit [MeasurableSpace (auxiliaryQuotient d)] [BorelSpace (auxiliaryQuotient d)] in
theorem integrable_genuineCharacter [dt.IsHaarMeasure] (hf : Continuous f.val) :
    Integrable (fun p => f.val p * (ξ.val p : ℂ)) (rootCoverMeasure dt hl) := by
  have := rootCover_compact hl
  have := rootCoverMeasure_isHaarMeasure dt hl
  exact (hf.mul (Units.continuous_val.comp ξ.val.continuous)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [MeasurableSpace (rootCover d)] [BorelSpace (rootCover d)] in
theorem integrable_auxiliaryCharacter [dt.IsHaarMeasure] (A : auxiliarySpace ρ.toMonoidHom)
    (η : CharacterOver (scalarUnits d) (lambdaOne ρ.toMonoidHom)) (hA : Continuous A.val) :
    Integrable (auxiliaryCharacterProduct ρ A η) (auxiliaryQuotientMeasure dt) := by
  have := (hilbertQuotient d).toHomeomorph.symm.compactSpace
  have := auxiliaryQuotientMeasure_isHaarMeasure dt
  exact (auxiliaryCharacterProduct_continuous ρ A η hA).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [MeasurableSpace (auxiliaryQuotient d)] [BorelSpace (auxiliaryQuotient d)] in
theorem integral_genuineCharacter (hf : Continuous f.val) :
    ∫ p, f.val p * (ξ.val p : ℂ) ∂rootCoverMeasure dt hl =
      ∫ z, f.val (rootSection d z) * (ξ.val (rootSection d z) : ℂ) ∂dt := by
  have hc := (hf.comp (rootSection_continuous d)).mul
    (Units.continuous_val.comp (ξ.val.continuous.comp (rootSection_continuous d)))
  refine Eq.trans ?_ (integral_rootProjection dt hl hc)
  apply integral_congr_ae
  filter_upwards with p
  exact genuineCharacterProduct_section hl f ξ p

omit [MeasurableSpace (rootCover d)] [BorelSpace (rootCover d)] in
theorem integral_auxiliaryCharacter :
    ∫ q, auxiliaryCharacterProduct ρ (auxiliaryComparison ρ.toMonoidHom hl f)
        (characterComparison hl ρ ξ) q ∂auxiliaryQuotientMeasure dt =
      ∫ z, f.val (rootSection d z) * (ξ.val (rootSection d z) : ℂ) ∂dt := by
  simp_rw [auxiliaryCharacterProduct_comparison]
  exact integral_hilbertQuotient dt (fun z =>
    f.val (rootSection d z) * (ξ.val (rootSection d z) : ℂ))

/-- Matching functions paired with the corresponding characters have equal integrals. -/
theorem integral_characterComparison (hf : Continuous f.val) :
    ∫ q, auxiliaryCharacterProduct ρ (auxiliaryComparison ρ.toMonoidHom hl f)
        (characterComparison hl ρ ξ) q ∂auxiliaryQuotientMeasure dt =
      ∫ p, f.val p * (ξ.val p : ℂ) ∂rootCoverMeasure dt hl :=
  (integral_auxiliaryCharacter hl ρ dt f ξ).trans (integral_genuineCharacter hl dt f ξ hf).symm

omit [MeasurableSpace (auxiliaryQuotient d)] [BorelSpace (auxiliaryQuotient d)] in
theorem integral_genuineEquiv (θ : Torus d →ₜ* ℂˣ) {g : Torus d → ℂ} (hg : Continuous g) :
    ∫ p, (genuineEquiv hl g).val p * ((genuineCharacterEquiv hl θ).val p : ℂ)
        ∂rootCoverMeasure dt hl = ∫ z, g z * (θ z : ℂ) ∂dt := by
  rw [integral_genuineCharacter hl dt _ _ ((genuineEquiv_continuous_iff hl g).mpr hg)]
  simp only [genuineEquiv_apply, genuineCharacterEquiv_apply, rootProjection_section,
    liftSign_section, mul_one, Units.val_one]

omit [MeasurableSpace (rootCover d)] [BorelSpace (rootCover d)] in
theorem integral_auxiliaryLift (θ : Torus d →ₜ* ℂˣ) (g : Torus d → ℂ) :
    ∫ q, auxiliaryCharacterProduct ρ (auxiliaryLift ρ.toMonoidHom g) (auxiliaryDual ρ θ) q
        ∂auxiliaryQuotientMeasure dt = ∫ z, g z * (θ z : ℂ) ∂dt := by
  refine Eq.trans ?_ (integral_hilbertQuotient dt (fun z => g z * (θ z : ℂ)))
  apply integral_congr_ae
  filter_upwards with q
  induction q using QuotientGroup.induction_on with
  | _ y =>
    rw [auxiliaryCharacterProduct_mk, auxiliaryLift_apply, auxiliaryDual_apply,
      hilbertQuotient_mk, mul_assoc]
    congr 1
    exact congrArg Units.val (mul_div_cancel _ _)

end Langlands.Endoscopy.EllipticSL2
