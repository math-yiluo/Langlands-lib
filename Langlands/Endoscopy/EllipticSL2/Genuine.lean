import Langlands.Endoscopy.EllipticSL2.RootCover

/-! # Genuine functions and characters for the elliptic SL₂ root cover -/

noncomputable section

open Langlands.LocalClassField

namespace Langlands.Endoscopy.EllipticSL2

variable {F : Type} [Field F] {d : F} [Fact (¬ IsSquare d)]

/-- The character of the root cover obtained by descending χ on extension units. -/
def rootChi {χ : (Extension d)ˣ →* ℂˣ} (hχ : IsChi d χ) : rootCover d →* ℂˣ :=
  (QuotientGroup.lift (scalarNorms d) χ (by
    rintro _ ⟨u, hu, rfl⟩
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    rw [hχ, normSign]
    exact ite_eq_left hu)).comp ((MonoidHom.snd _ _).comp (rootCover d).subtype)

theorem rootChi_section {χ : (Extension d)ˣ →* ℂˣ} (hχ : IsChi d χ) (z : Torus d) :
    rootChi hχ (rootSection d z) = χ z.val := rfl

theorem rootChi_kernel {χ : (Extension d)ˣ →* ℂˣ} (hχ : IsChi d χ) (u : Fˣ) :
    (rootChi hχ (rootKernel d u) : ℂ) = normWeight d (u : F) := by
  rw [normWeight_unit]
  exact hχ u

/-- The genuine subspace of all complex functions on the root cover. -/
def genuineSpace (d : F) [Fact (¬ IsSquare d)] : Submodule ℂ (rootCover d → ℂ) where
  carrier := {f | ∀ p u, f (p * rootKernel d u) = f p * normWeight d (u : F)}
  zero_mem' := by intro p u; simp
  add_mem' := by intro f g hf hg p u; simp only [Pi.add_apply, hf p u, hg p u, add_mul]
  smul_mem' := by intro a f hf p u; simp only [Pi.smul_apply, smul_eq_mul, hf p u, mul_assoc]

theorem genuineSpace_iff (f : rootCover d → ℂ) : f ∈ genuineSpace d ↔
    ∀ p u, f (p * rootKernel d u) = f p * normWeight d (u : F) := Iff.rfl

theorem genuineCharacter_iff (μ : rootCover d →* ℂˣ) :
    (fun p => (μ p : ℂ)) ∈ genuineSpace d ↔
      ∀ u, (μ (rootKernel d u) : ℂ) = normWeight d (u : F) := by
  rw [genuineSpace_iff]
  exact ⟨fun h u => by simpa using h 1 u, fun h p u => by rw [map_mul, Units.val_mul, h]⟩

theorem rootChi_genuine {χ : (Extension d)ˣ →* ℂˣ} (hχ : IsChi d χ) :
    (fun p => (rootChi hχ p : ℂ)) ∈ genuineSpace d :=
  (genuineCharacter_iff _).mpr (rootChi_kernel hχ)

variable [CharZero F] (hl : LocalClasses d)

/-- Sign of the lift relative to the section `z ↦ (z,[z])`. -/
def liftSign (hl : LocalClasses d) : rootCover d →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp
    ((MonoidHom.snd _ _).comp (rootSplit hl).toMonoidHom)

theorem liftSign_section_mul (z : Torus d) (u : Fˣ) :
    (liftSign hl (rootSection d z * rootKernel d u) : ℂ) = normWeight d (u : F) :=
  rootSplit_snd hl z u

@[simp] theorem liftSign_section (z : Torus d) : liftSign hl (rootSection d z) = 1 := by
  apply Units.ext
  simpa using liftSign_section_mul hl z 1

@[simp] theorem liftSign_kernel (u : Fˣ) :
    (liftSign hl (rootKernel d u) : ℂ) = normWeight d (u : F) := by
  simpa using liftSign_section_mul hl 1 u

theorem liftSign_sq (p : rootCover d) : (liftSign hl p : ℂ) ^ 2 = 1 := by
  obtain ⟨z, u, rfl⟩ := rootCover_cases p
  rw [liftSign_section_mul, normWeight_sq u.ne_zero]

theorem genuine_eval {f : rootCover d → ℂ} (hf : f ∈ genuineSpace d) (p : rootCover d) :
    f p = f (rootSection d (rootProjection d p)) * (liftSign hl p : ℂ) := by
  obtain ⟨z, u, rfl⟩ := rootCover_cases p
  rw [liftSign_section_mul, map_mul, rootProjection_section, rootProjection_kernel, mul_one]
  exact (genuineSpace_iff _).mp hf _ _

/-- Extension by the sign and restriction to the section are inverse linear maps. -/
def genuineEquiv (hl : LocalClasses d) : (Torus d → ℂ) ≃ₗ[ℂ] genuineSpace d where
  toFun f := ⟨fun p => f (rootProjection d p) * (liftSign hl p : ℂ), by
    rw [genuineSpace_iff]
    intro p u
    simp [mul_assoc]⟩
  invFun f z := f.val (rootSection d z)
  left_inv f := by funext z; simp
  right_inv f := by
    apply Subtype.ext
    funext p
    exact (genuine_eval hl f.property p).symm
  map_add' f g := by apply Subtype.ext; funext p; exact add_mul _ _ _
  map_smul' a f := by apply Subtype.ext; funext p; exact mul_assoc _ _ _

theorem genuineEquiv_apply (f : Torus d → ℂ) (p : rootCover d) :
    (genuineEquiv hl f).val p = f (rootProjection d p) * (liftSign hl p : ℂ) := rfl

/-- All genuine group characters, parametrized by ordinary torus characters. -/
def genuineCharacters (hl : LocalClasses d) : (Torus d →* ℂˣ) ≃
    {μ : rootCover d →* ℂˣ // (fun p => (μ p : ℂ)) ∈ genuineSpace d} where
  toFun θ := ⟨θ.comp (rootProjection d) * liftSign hl, (genuineCharacter_iff _).mpr (by
    intro u; simp)⟩
  invFun μ := μ.val.comp (rootSection d)
  left_inv θ := by ext z; simp
  right_inv μ := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro p
    apply Units.ext
    exact (genuine_eval hl μ.property p).symm

theorem rootChi_comparison {χ : (Extension d)ˣ →* ℂˣ} (hχ : IsChi d χ)
    {θ : Torus d →* ℂˣ} (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1) :
    rootChi hχ * θ.comp (rootProjection d) = liftSign hl := by
  apply MonoidHom.ext
  intro p
  obtain ⟨z, u, rfl⟩ := rootCover_cases p
  rw [MonoidHom.mul_apply, MonoidHom.comp_apply, map_mul (rootProjection d),
    rootProjection_section, rootProjection_kernel, mul_one, map_mul (liftSign hl),
    liftSign_section, one_mul, map_mul (rootChi hχ),
    rootChi_section, (hχ.comparison_iff θ).mp hθ]
  have he : rootChi hχ (rootKernel d u) = liftSign hl (rootKernel d u) :=
    Units.ext ((rootChi_kernel hχ u).trans (liftSign_kernel hl u).symm)
  change χ z.val * _ * (χ z.val)⁻¹ = _
  rw [he, mul_comm (χ z.val), mul_inv_cancel_right]

end Langlands.Endoscopy.EllipticSL2
