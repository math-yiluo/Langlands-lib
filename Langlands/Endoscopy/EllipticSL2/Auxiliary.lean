import Langlands.Endoscopy.EllipticSL2.CoverFactor

/-! # Auxiliary torus and fibre product for the elliptic SL₂ calculation -/

noncomputable section

open scoped MatrixGroups

namespace Langlands.Endoscopy.EllipticSL2

variable {F : Type} [Field F] {d : F}

/-- Pullback of the root cover to the induced torus with points `Eˣ`. -/
def auxiliaryPullback (d : F) : Subgroup ((Extension d)ˣ × rootCover d) where
  carrier := {p | hilbertMap d p.1 = rootProjection d p.2}
  one_mem' := by change hilbertMap d 1 = rootProjection d 1; simp
  mul_mem' := by
    intro p q hp hq
    change hilbertMap d (p.1 * q.1) = rootProjection d (p.2 * q.2)
    rw [map_mul, hp, hq, map_mul]
  inv_mem' := by
    intro p hp
    change hilbertMap d (p.1)⁻¹ = rootProjection d (p.2)⁻¹
    rw [map_inv, hp, map_inv]

def auxiliarySection (d : F) : (Extension d)ˣ →* auxiliaryPullback d where
  toFun y := ⟨(y, rootSection d (hilbertMap d y)), rfl⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' _ _ := by apply Subtype.ext; simp

def auxiliaryKernel (d : F) : Fˣ →* auxiliaryPullback d where
  toFun u := ⟨(1, rootKernel d u), map_one (hilbertMap d)⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' _ _ := by apply Subtype.ext; simp

def auxiliaryCenter (d : F) : Fˣ →* auxiliaryPullback d where
  toFun u := ⟨(scalarUnits d u, 1), by
    change hilbertMap d (scalarUnits d u) = rootProjection d 1
    rw [hilbertMap_scalarUnits, map_one]⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' _ _ := by apply Subtype.ext; simp

variable (ρ : (Extension d)ˣ →* ℂˣ)

/-- The central character convention in which functions transform by `λ₁⁻¹`. -/
def lambdaOne : Fˣ →* ℂˣ := (ρ.comp (scalarUnits d))⁻¹

/-- Functions on the auxiliary torus with the prescribed scalar transformation. -/
def auxiliarySpace : Submodule ℂ ((Extension d)ˣ → ℂ) where
  carrier := {f | ∀ y u, f (y * scalarUnits d u) = f y * ((lambdaOne ρ u)⁻¹ : ℂˣ).val}
  zero_mem' := by intro y u; simp
  add_mem' := by intro f g hf hg y u; simp only [Pi.add_apply, hf y u, hg y u, add_mul]
  smul_mem' := by intro a f hf y u; simp only [Pi.smul_apply, smul_eq_mul, hf y u, mul_assoc]

theorem auxiliarySpace_iff (f : (Extension d)ˣ → ℂ) : f ∈ auxiliarySpace ρ ↔
    ∀ y u, f (y * scalarUnits d u) = f y * (ρ (scalarUnits d u) : ℂ) := by
  change (∀ y u, f (y * scalarUnits d u) = f y * ((lambdaOne ρ u)⁻¹ : ℂˣ).val) ↔ _
  simp only [lambdaOne, MonoidHom.inv_apply, MonoidHom.comp_apply, inv_inv]

/-- Twisting the pullback of functions along `y ↦ y / star y`. -/
def auxiliaryLift : (Torus d → ℂ) →ₗ[ℂ] auxiliarySpace ρ where
  toFun f := ⟨fun y => f (hilbertMap d y) * (ρ y : ℂ), by
    rw [auxiliarySpace_iff]
    intro y u
    simp [hilbertMap_scalarUnits, mul_assoc]⟩
  map_add' f g := by apply Subtype.ext; funext y; exact add_mul _ _ _
  map_smul' a f := by apply Subtype.ext; funext y; exact mul_assoc _ _ _

theorem auxiliaryLift_apply (f : Torus d → ℂ) (y : (Extension d)ˣ) :
    (auxiliaryLift ρ f).val y = f (hilbertMap d y) * (ρ y : ℂ) := rfl

variable [Fact (¬ IsSquare d)] [CharZero F]

theorem auxiliaryLift_bijective : Function.Bijective (auxiliaryLift ρ) := by
  constructor
  · intro f g he
    funext z
    obtain ⟨y, rfl⟩ := hilbertMap_surjective z
    exact mul_right_cancel₀ (ρ y).ne_zero (congrArg (fun h : auxiliarySpace ρ => h.val y) he)
  · intro f
    choose r hr using (hilbertMap_surjective (d := d))
    refine ⟨fun z => f.val (r z) / (ρ (r z) : ℂ), Subtype.ext ?_⟩
    funext y
    let x := r (hilbertMap d y)
    obtain ⟨u, hu⟩ := (hilbertMap_eq_one_iff (d := d) (y / x)).mp (by
      rw [map_div, show hilbertMap d x = hilbertMap d y from hr _, div_self'])
    have hy : x * scalarUnits d u = y := by rw [hu, mul_div_cancel]
    change f.val x / (ρ x : ℂ) * (ρ y : ℂ) = f.val y
    rw [← hy, (auxiliarySpace_iff ρ _).mp f.property, map_mul, Units.val_mul,
      ← mul_assoc, div_mul_cancel₀ _ (ρ x).ne_zero]

variable (hl : LocalClasses d)

/-- Comparison character on pairs with the same projection to the norm-one group. -/
def auxiliaryMu (hl : LocalClasses d) : auxiliaryPullback d →* ℂˣ where
  toFun p := liftSign hl p.val.2 * ρ p.val.1
  map_one' := by simp
  map_mul' p q := by
    simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, map_mul]
    exact mul_mul_mul_comm (liftSign hl p.val.2) (liftSign hl q.val.2) (ρ p.val.1) (ρ q.val.1)

theorem auxiliaryMu_center (u : Fˣ) :
    auxiliaryMu ρ hl (auxiliaryCenter d u) = (lambdaOne ρ u)⁻¹ := by
  change liftSign hl 1 * ρ (scalarUnits d u) = ((ρ (scalarUnits d u))⁻¹)⁻¹
  rw [map_one, one_mul, inv_inv]

theorem auxiliaryMu_kernel (u : Fˣ) :
    (auxiliaryMu ρ hl (auxiliaryKernel d u) : ℂ) = normWeight d (u : F) := by
  change ((liftSign hl (rootKernel d u) * ρ 1 : ℂˣ) : ℂ) = _
  rw [map_one, mul_one, liftSign_kernel]

theorem auxiliaryMu_section (y : (Extension d)ˣ) :
    auxiliaryMu ρ hl (auxiliarySection d y) = ρ y := by
  change liftSign hl (rootSection d _) * ρ y = _
  rw [liftSign_section, one_mul]

theorem auxiliaryMu_unique (μ : auxiliaryPullback d →* ℂˣ)
    (hμ : ∀ u, (μ (auxiliaryKernel d u) : ℂ) = normWeight d (u : F))
    (hρ : ∀ y, μ (auxiliarySection d y) = ρ y) : μ = auxiliaryMu ρ hl := by
  apply MonoidHom.ext
  intro p
  obtain ⟨z, u, hu⟩ := rootCover_cases p.val.2
  have he : hilbertMap d p.val.1 = z := by
    rw [show hilbertMap d p.val.1 = rootProjection d p.val.2 from p.property, ← hu]; simp
  have hp : auxiliarySection d p.val.1 * auxiliaryKernel d u = p := by
    apply Subtype.ext
    change (p.val.1 * 1, rootSection d (hilbertMap d p.val.1) * rootKernel d u) = p.val
    rw [he, hu, mul_one]
  have hk := Units.ext ((hμ u).trans (auxiliaryMu_kernel ρ hl u).symm)
  rw [← hp, map_mul, map_mul, hρ, auxiliaryMu_section, hk]

/-- Two-way passage between genuine functions and auxiliary functions. -/
def auxiliaryComparison (hl : LocalClasses d) : genuineSpace d ≃ₗ[ℂ] auxiliarySpace ρ :=
  (genuineEquiv hl).symm.trans (LinearEquiv.ofBijective _ (auxiliaryLift_bijective ρ))

theorem auxiliaryComparison_apply (f : genuineSpace d) (p : auxiliaryPullback d) :
    (auxiliaryComparison ρ hl f).val p.val.1 = f.val p.val.2 * (auxiliaryMu ρ hl p : ℂ) := by
  change f.val (rootSection d (hilbertMap d p.val.1)) * (ρ p.val.1 : ℂ) =
    f.val p.val.2 * ((liftSign hl p.val.2 * ρ p.val.1 : ℂˣ) : ℂ)
  rw [show hilbertMap d p.val.1 = rootProjection d p.val.2 from p.property,
    genuine_eval hl f.property p.val.2, Units.val_mul, mul_assoc,
    ← mul_assoc (↑(liftSign hl p.val.2) : ℂ), ← sq, liftSign_sq, one_mul]

variable {χ : (Extension d)ˣ →* ℂˣ} {θ : Torus d →* ℂˣ}

theorem auxiliaryMu_rootChi (hχ : IsChi d χ)
    (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1) (p : auxiliaryPullback d) :
    auxiliaryMu ρ hl p = rootChi hχ p.val.2 * (θ (hilbertMap d p.val.1) * ρ p.val.1) := by
  change liftSign hl p.val.2 * ρ p.val.1 = _
  rw [← rootChi_comparison hl hχ hθ, MonoidHom.mul_apply, MonoidHom.comp_apply,
    show hilbertMap d p.val.1 = rootProjection d p.val.2 from p.property, mul_assoc]

/-- Classical factor for the character on the auxiliary torus twisted by `ρ`. -/
def pinnedAuxiliary (χ : (Extension d)ˣ →* ℂˣ) (θ : Torus d →* ℂˣ)
    (s t : Fˣ) (δ : SL(2, F)) : auxiliarySpace ρ :=
  auxiliaryLift ρ (fun z => pinnedClassical χ θ s t z δ)

theorem pinnedAuxiliary_comparison (hχ : IsChi d χ)
    (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1)
    (s t : Fˣ) (p : auxiliaryPullback d) (δ : SL(2, F)) :
    (pinnedAuxiliary ρ χ θ s t δ).val p.val.1 = pinnedRoot t p.val.2 δ * (auxiliaryMu ρ hl p : ℂ) := by
  rw [pinnedAuxiliary, auxiliaryLift_apply,
    show hilbertMap d p.val.1 = rootProjection d p.val.2 from p.property,
    pinnedRoot_comparison hl hχ hθ, mul_assoc]
  rfl

theorem whittakerAuxiliary_comparison (hχ : IsChi d χ)
    (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1)
    (L : ℂ) (s t : Fˣ) (p : auxiliaryPullback d) (δ : SL(2, F)) :
    (auxiliaryLift ρ (fun z => whittakerClassical χ θ L s t z δ)).val p.val.1 =
      whittakerRoot L t p.val.2 δ * (auxiliaryMu ρ hl p : ℂ) := by
  rw [auxiliaryLift_apply, whittakerClassical, whittakerRoot, mul_assoc, mul_assoc]
  exact congrArg (L⁻¹ * ·) (pinnedAuxiliary_comparison ρ hl hχ hθ s t p δ)

end Langlands.Endoscopy.EllipticSL2
