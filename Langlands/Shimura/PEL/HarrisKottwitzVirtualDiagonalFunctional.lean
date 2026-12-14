import Langlands.Shimura.PEL.HarrisKottwitzVirtualFormCentralizer
import Langlands.Shimura.PEL.HarrisKottwitzVirtualChangeCommutant
import Langlands.Shimura.PEL.HarrisHodgeInput

/-! # Detecting the comparison multiplier on a translate of the diagonal -/

noncomputable section

open NumberField Langlands.GroupScheme.SU3Root
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualForms

section Descent

variable {F R : Type} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    [CommRing R] [Algebra ℚ R]

/-- The pairing induced by multiplication and a linear functional. -/
def productForm (f : F →ₗ[ℚ] ℚ) : LinearMap.BilinForm ℚ F :=
  (LinearMap.mul ℚ F).compr₂ f

omit [FiniteDimensional ℚ F] in
theorem productForm_nondegenerate (f : F →ₗ[ℚ] ℚ) (hf : f ≠ 0) :
    (productForm f).Nondegenerate := by
  have h (x : F) (hx : ∀ y, f (x * y) = 0) : x = 0 := by
    by_contra hn
    apply hf
    ext y
    simpa [hn] using hx (x⁻¹ * y)
  exact ⟨h, fun x hx => h x fun y => (congrArg f (mul_comm x y)).trans (hx y)⟩

/-- A multiplier of the extended field algebra is rational if the functional
obtained by multiplying by it takes prescribed rational values on the field. -/
theorem rational_multiplier (f : F →ₗ[ℚ] ℚ) (hf : f ≠ 0)
    (φ : R ⊗[ℚ] F →ₗ[R] R)
    (hφ : ∀ x, φ (1 ⊗ₜ[ℚ] x) = algebraMap ℚ R (f x))
    (d : R ⊗[ℚ] F) (g : F →ₗ[ℚ] ℚ)
    (hg : ∀ x, φ (d * (1 ⊗ₜ[ℚ] x)) = algebraMap ℚ R (g x)) :
    ∃ a : F, d = (1 : R) ⊗ₜ[ℚ] a := by
  let B := productForm f
  let e := B.toDual (productForm_nondegenerate f hf)
  obtain ⟨a, ha⟩ := e.surjective g
  let := perfect_baseChange (R := R) B (productForm_nondegenerate f hf)
  have he (x : R ⊗[ℚ] F) (y : F) : B.baseChange R x (1 ⊗ₜ[ℚ] y) = φ (x * (1 ⊗ₜ[ℚ] y)) := by
    induction x using TensorProduct.inductionOn with
    | add x z hx hz => simp only [map_add, add_mul, LinearMap.add_apply, hx, hz]
    | tmul r z =>
      rw [LinearMap.BilinForm.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [show r ⊗ₜ[ℚ] (z * y) = r • ((1 : R) ⊗ₜ[ℚ] (z * y)) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, hφ, smul_eq_mul]
      simp [B, productForm, Algebra.algebraMap_eq_smul_one, mul_comm]
  refine ⟨a, (LinearMap.IsPerfPair.bijective_left (B.baseChange R)).1 ?_⟩
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add, map_add, hy, hz]
  | tmul r y =>
    rw [show r ⊗ₜ[ℚ] y = r • ((1 : R) ⊗ₜ[ℚ] y) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, map_smul, he, he, hg,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, hφ, ← ha]
    rfl

end Descent

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n) (γ : D.rationalInvolution.similitudes)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "M" => D.similitudeSubfield γ
local notation "H" => D.harrisHodgePELForm C

/-- Restrict the Hodge pairing to a translate of the diagonal copy of the
field, with the translating element as first argument. -/
def diagonalFunctional (a : A) : M →ₗ[ℚ] ℚ :=
  ((H) a).comp (((LinearMap.mul ℚ A) a).comp
    (RingHom.toRatAlgHom (M).val.toRingHom).toLinearMap)

theorem exists_diagonalFunctional (hD : D.IsDivision) :
    ∃ a : Aˣ, diagonalFunctional D γ C a.val ≠ 0 := by
  let := D.divisionRingOfIsDivision hD
  by_contra! h
  have hz (x : A) (k : K) : (H) x (x * algebraMap K A k) = 0 := by
    by_cases hx : x = 0
    · simp [hx]
    exact LinearMap.congr_fun (h (Units.mk0 x hx)) (algebraMap K M k)
  apply cmConjugation_ne_one E K
  ext k
  apply (algebraMap K A).injective
  change algebraMap K A (cmConjugation E K k) = algebraMap K A k
  apply sub_eq_zero.mp
  apply (D.harrisHodgePELForm_nondegenerate C).2
  intro x
  have hh := hz (x + 1) k
  rw [map_add, LinearMap.add_apply, add_mul, map_add, map_add, hz, hz, zero_add, add_zero,
      one_mul, ← (D.harrisHodgePELForm_isAlt C).neg_eq (x * algebraMap K A k) 1,
      D.harrisHodgePELForm_right C,
      D.onCenter, one_mul] at hh
  rw [map_sub]
  linarith

variable (hD : D.IsDivision) (R : Type) [CommRing R] [Algebra ℚ R] [Nontrivial R]
local notation "j" => inclusion D γ R
local notation "c" => VirtualChange.conjugation D γ hD
local notation "HR" => D.harrisHodgePELFormBaseChange C R

/-- Detect rationality of the self-adjoint comparison unit by evaluating
one row of the form on a translate of the commutant. -/
theorem rational_of_diagonal (a : A) (ha : diagonalFunctional D γ C a ≠ 0)
    (g : M →ₗ[ℚ] ℚ) :
    letI := D.similitudeSubfieldField γ hD
    ∀ d : (R ⊗[ℚ] M)ˣ, Algebra.TensorProduct.map (AlgHom.id R R) (c) d.val = d.val →
      (∀ x : M, (HR) (1 ⊗ₜ[ℚ] a) ((1 ⊗ₜ[ℚ] (a * x.val)) * j d.val) = algebraMap ℚ R (g x)) →
      ∃ b : VirtualChange (D := D) γ, d.val = (1 : R) ⊗ₜ[ℚ] b.val.val := by
  let := D.similitudeSubfieldField γ hD
  let := D.finite
  let : FiniteDimensional ℚ M := Module.Finite.trans K M
  intro d hd hg
  let u := (1 : R) ⊗ₜ[ℚ] a
  let φ : R ⊗[ℚ] M →ₗ[R] R := ((HR) u).comp (((LinearMap.mul R _) u).comp (j).toLinearMap)
  have hφ (x : M) : φ (1 ⊗ₜ[ℚ] x) = algebraMap ℚ R (diagonalFunctional D γ C a x) := by
    change (HR) ((1 : R) ⊗ₜ[ℚ] a) ((1 ⊗ₜ[ℚ] a) * (1 ⊗ₜ[ℚ] x.val)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, D.harrisHodgePELFormBaseChange_tmul,
      one_mul, mul_one]
    rfl
  have hg' (x : M) : φ (d.val * (1 ⊗ₜ[ℚ] x)) = algebraMap ℚ R (g x) := by
    change (HR) u ((1 ⊗ₜ[ℚ] a) * j (d.val * (1 ⊗ₜ[ℚ] x))) = _
    rw [mul_comm d.val, map_mul (j), ← mul_assoc, inclusion_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    exact hg x
  obtain ⟨b, hb⟩ := rational_multiplier _ ha φ hφ d.val g hg'
  have hn : b ≠ 0 := by
    rintro rfl
    exact d.ne_zero (hb.trans (TensorProduct.tmul_zero _ _))
  have hc : c b = b := by
    apply (Algebra.TensorProduct.includeRight : M →ₐ[ℚ] R ⊗[ℚ] M).injective
    rw [hb] at hd
    exact hd
  exact ⟨⟨Units.mk0 b hn, congrArg Subtype.val hc⟩, hb⟩

local notation "V" => (R ⊗[ℚ] A)
local notation "a₀" => ((D.rationalInvolution.underlyingUnit γ) : A)

include hD in
/-- Rationality on one translate suffices for a rational correction of the
whole form when the adjoints agree on the left action and on the generator. -/
theorem exists_change_of_diagonal [Module.Finite ℚ A] (hreg : IsRegularRational D γ)
    (B : LinearMap.BilinForm R V) [B.IsPerfPair] (hb : B.IsAlt)
    (hl : ∀ a x y, B (a * x) y = B x
      ((D.harrisHodgePELAlgebra C).rationalInvolution.baseChange R a * y))
    (hr : ∀ x y, B (x * (1 ⊗ₜ[ℚ] a₀)) y = B x (y * (1 ⊗ₜ[ℚ] D.rationalInvolution a₀)))
    (a : A) (ha : diagonalFunctional D γ C a ≠ 0) (g : M →ₗ[ℚ] ℚ)
    (hg : ∀ x : M, B (1 ⊗ₜ[ℚ] a) (1 ⊗ₜ[ℚ] (a * x.val)) = algebraMap ℚ R (g x)) :
    ∃ b : VirtualChange (D := D) γ, ∀ x y, B x (y * (1 ⊗ₜ[ℚ] b.value)) = (HR) x y := by
  let := D.similitudeSubfieldField γ hD
  let : (HR).IsPerfPair := perfect_baseChange _ (D.harrisHodgePELForm_nondegenerate C)
  obtain ⟨d, hd, he⟩ := exists_fixed_unit D γ hD R (HR) B hreg
    (D.harrisHodgePELFormBaseChange_isAlt C R) hb
    (fun z => ⟨_, D.harrisHodgePELFormBaseChange_left C R z, hl z⟩)
    (fun z x y => by rw [D.harrisHodgePELFormBaseChange_right C R, AlgebraInvolution.baseChange_tmul]) hr
  obtain ⟨b, hb'⟩ := rational_of_diagonal D γ C hD R a ha g d hd (fun x => (he _ _).trans (hg x))
  have hc : Units.map (c).toMonoidHom b.val = b.val := Units.ext (Subtype.ext b.property)
  have hi : Units.map (c).toMonoidHom b.val⁻¹ = b.val⁻¹ := by rw [map_inv, hc]
  let b' : VirtualChange (D := D) γ := ⟨b.val⁻¹, congrArg (fun z : (M)ˣ => z.val.val) hi⟩
  have hm : b'.value * b.value = 1 := congrArg Subtype.val b.val.inv_val
  refine ⟨b', fun x y => ?_⟩
  rw [← he, hb', inclusion_tmul, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, hm, one_mul]
  exact congrArg ((HR) x) (mul_one y)

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualForms
