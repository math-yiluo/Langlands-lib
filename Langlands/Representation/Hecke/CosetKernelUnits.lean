import Langlands.Representation.Hecke.CosetKernel

/-!
# Units of the coset-kernel Hecke algebra

For a group `G`, a subgroup `J` and a representation `ρ` of `J`, this module records when a
Hecke kernel is invertible for coset convolution (`IsConvUnit`), shows that invertible kernels
are closed under convolution and under multiplication by unit scalars, and that a quadratic
relation `f * f = a • e + b • f` with `a` a unit makes `f` invertible. It also identifies a
Hecke kernel supported on one double coset `J x⁻¹ J` with `cosetKernel ρ x (f x⁻¹)`.
-/

noncomputable section

namespace Langlands.Hecke.CosetKernel

universe uG uk uW

variable {G : Type uG} [Group G] {J : Subgroup G}
variable {k : Type uk} [CommRing k] {W : Type uW} [AddCommGroup W] [Module k W]
  {ρ : Representation k J W}

section Closure

variable {f f' : G → W →ₗ[k] W}

theorem IsHeckeKernel.add (hf : IsHeckeKernel ρ f) (hf' : IsHeckeKernel ρ f') :
    IsHeckeKernel ρ (f + f') where
  left_mul a g := by
    simp only [Pi.add_apply, hf.left_mul, hf'.left_mul, LinearMap.comp_add]
  mul_right g b := by
    simp only [Pi.add_apply, hf.mul_right, hf'.mul_right, LinearMap.add_comp]

theorem IsHeckeKernel.smul (c : k) (hf : IsHeckeKernel ρ f) : IsHeckeKernel ρ (c • f) where
  left_mul a g := by
    simp only [Pi.smul_apply, hf.left_mul, LinearMap.comp_smul]
  mul_right g b := by
    simp only [Pi.smul_apply, hf.mul_right, LinearMap.smul_comp]

theorem isCosetFinite_add (hf : IsCosetFinite J f) (hf' : IsCosetFinite J f') :
    IsCosetFinite J (f + f') := by
  constructor
  · refine (hf.1.union hf'.1).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    by_cases h : f g = 0
    · right
      refine mk_mem_cosetSupport (φ := f') fun h' => hg ?_
      simp [h, h']
    · exact Or.inl (mk_mem_cosetSupport h)
  · refine (hf.2.union hf'.2).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    by_cases h : f g⁻¹ = 0
    · right
      refine mk_mem_cosetSupport (φ := fun g => f' g⁻¹) fun h' => hg ?_
      simp [h, h']
    · exact Or.inl (mk_mem_cosetSupport (φ := fun g => f g⁻¹) h)

theorem isCosetFinite_smul (c : k) (hf : IsCosetFinite J f) : IsCosetFinite J (c • f) :=
  ⟨hf.1.subset (cosetSupport_subset fun g h => by simp [h]),
    hf.2.subset (cosetSupport_subset (φ := fun g => (c • f) g⁻¹) fun g h => by simp [h])⟩

end Closure

variable (J ρ) in
/-- A kernel `f` is invertible for coset convolution: there is a coset-finite Hecke kernel `p`
with `f * p = p * f = unit ρ`. -/
def IsConvUnit (f : G → W →ₗ[k] W) : Prop :=
  ∃ p : G → W →ₗ[k] W, IsHeckeKernel ρ p ∧ IsCosetFinite J p ∧
    conv J f p = unit ρ ∧ conv J p f = unit ρ

theorem isConvUnit_unit : IsConvUnit J ρ (unit ρ) :=
  ⟨unit ρ, isHeckeKernel_unit, isCosetFinite_unit, conv_unit isHeckeKernel_unit,
    conv_unit isHeckeKernel_unit⟩

/-- Invertible kernels are closed under coset convolution. -/
theorem IsConvUnit.conv {f g : G → W →ₗ[k] W} (hf : IsHeckeKernel ρ f) (hff : IsCosetFinite J f)
    (hg : IsHeckeKernel ρ g) (hgf : IsCosetFinite J g) (hfu : IsConvUnit J ρ f)
    (hgu : IsConvUnit J ρ g) : IsConvUnit J ρ (CosetKernel.conv J f g) := by
  obtain ⟨p, hp, hpf, hfp, hpf'⟩ := hfu
  obtain ⟨q, hq, hqf, hgq, hqg⟩ := hgu
  refine ⟨CosetKernel.conv J q p, hq.conv hp hqf.1, hq.isCosetFinite_conv hqf hpf, ?_, ?_⟩
  · rw [conv_assoc hg (hq.conv hp hqf.1) hff.1 hgf.1, ← conv_assoc hq hp hgf.1 hqf.1, hgq,
      unit_conv hp, hfp]
  · rw [conv_assoc hp (hf.conv hg hff.1) hqf.1 hpf.1, ← conv_assoc hf hg hpf.1 hff.1, hpf',
      unit_conv hg, hqg]

/-- A unit multiple of an invertible kernel is invertible. -/
theorem IsConvUnit.smul {f : G → W →ₗ[k] W} (hff : IsCosetFinite J f) (c : kˣ)
    (hfu : IsConvUnit J ρ f) : IsConvUnit J ρ ((c : k) • f) := by
  obtain ⟨p, hp, hpf, hfp, hpf'⟩ := hfu
  refine ⟨((c⁻¹ : kˣ) : k) • p, hp.smul _, isCosetFinite_smul _ hpf, ?_, ?_⟩
  · rw [conv_smul_left _ hff.1, conv_smul_right _ hff.1, hfp, smul_smul,
      Units.mul_inv, one_smul]
  · rw [conv_smul_left _ hpf.1, conv_smul_right _ hpf.1, hpf', smul_smul,
      Units.inv_mul, one_smul]

/-- **A quadratic relation gives an inverse.** If `f * f = a • unit ρ + b • f` with `a` a unit,
then `f` is invertible, with inverse `a⁻¹ • (f - b • unit ρ)`. -/
theorem isConvUnit_of_quadratic {f : G → W →ₗ[k] W} (hf : IsHeckeKernel ρ f)
    (hff : IsCosetFinite J f) (a : kˣ) (b : k)
    (hq : CosetKernel.conv J f f = (a : k) • unit ρ + b • f) : IsConvUnit J ρ f := by
  set p := ((a⁻¹ : kˣ) : k) • (f + (-b) • unit ρ) with hpdef
  have hp' : IsHeckeKernel ρ (f + (-b) • unit ρ) := hf.add (isHeckeKernel_unit.smul _)
  have hpf' : IsCosetFinite J (f + (-b) • unit ρ) :=
    isCosetFinite_add hff (isCosetFinite_smul _ isCosetFinite_unit)
  have hfu : CosetKernel.conv J f (unit ρ) = CosetKernel.conv J (unit ρ) f := by
    rw [conv_unit hf, unit_conv hf]
  have key₁ : CosetKernel.conv J f (f + (-b) • unit ρ) = (a : k) • unit ρ := by
    rw [conv_add_right hff.1, conv_smul_right _ hff.1, hq, conv_unit hf, neg_smul,
      add_neg_cancel_right]
  have key₂ : CosetKernel.conv J (f + (-b) • unit ρ) f = (a : k) • unit ρ := by
    rw [conv_add_left hff.1 (isCosetFinite_smul _ isCosetFinite_unit).1,
      conv_smul_left _ isCosetFinite_unit.1, hq, unit_conv hf, neg_smul, add_neg_cancel_right]
  refine ⟨p, hp'.smul _, isCosetFinite_smul _ hpf', ?_, ?_⟩
  · rw [hpdef, conv_smul_right _ hff.1, key₁, smul_smul, Units.inv_mul, one_smul]
  · rw [hpdef, conv_smul_left _ hpf'.1, key₂, smul_smul, Units.inv_mul, one_smul]

section SingleCoset

variable {f : G → W →ₗ[k] W} {x : G}

/-- The value of a Hecke kernel at `g` intertwines `ρ^{g⁻¹}` with `ρ`. -/
theorem IsHeckeKernel.isIntertwinerAt (hf : IsHeckeKernel ρ f) (g : G) :
    IsIntertwinerAt ρ g⁻¹ (f g) := by
  intro h h' hh' w
  have e : g * (h' : G) = (h : G) * g := by rw [hh']; group
  have := congrArg (fun L : W →ₗ[k] W => L w)
    (show f (g * h') = f (h * g) by rw [e])
  simpa [hf.mul_right, hf.left_mul] using this

/-- A Hecke kernel supported on `J x⁻¹ J` is `cosetKernel ρ x (f x⁻¹)`. -/
theorem eq_cosetKernel (hf : IsHeckeKernel ρ f)
    (hs : ∀ g, f g ≠ 0 → ∃ a b : J, g = a * x⁻¹ * b) : f = cosetKernel ρ x (f x⁻¹) := by
  have hT : IsIntertwinerAt ρ x (f x⁻¹) := by
    simpa using hf.isIntertwinerAt x⁻¹
  funext g
  by_cases hex : ∃ a b : J, g = a * x⁻¹ * b
  · obtain ⟨a, b, rfl⟩ := hex
    rw [cosetKernel_apply hT, hf.mul_right, hf.left_mul, LinearMap.comp_assoc]
  · rw [cosetKernel_of_not_mem hex]
    by_contra h
    exact hex (hs g h)

theorem cosetKernel_smul (c : k) (T : W →ₗ[k] W) :
    cosetKernel ρ x (c • T) = c • cosetKernel ρ x T := by
  funext g
  rw [Pi.smul_apply]
  by_cases hex : ∃ a b : J, g = a * x⁻¹ * b
  · unfold cosetKernel
    rw [dite_eq_left_of_eq_true (eq_true hex), dite_eq_left_of_eq_true (eq_true hex),
      LinearMap.smul_comp, LinearMap.comp_smul]
  · rw [cosetKernel_of_not_mem hex, cosetKernel_of_not_mem hex, smul_zero]

end SingleCoset

end Langlands.Hecke.CosetKernel
