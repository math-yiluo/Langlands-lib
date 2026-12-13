import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateConjugation
import Langlands.Shimura.PEL.HarrisKottwitzRegularRealCentralizer

/-! # Proof of complex conjugation on the elliptic field -/

open NumberField ComplexConjugate
open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

private theorem embedding_mem_spectrum {A M : Type} [Ring A] [Algebra ℚ A] [Nontrivial A]
    [Field M] [NumberField M] (ι : M →ₐ[ℚ] A) (τ : M →+* ℂ) (g : M) :
    τ g ∈ spectrum ℂ ((1 : ℂ) ⊗ₜ[ℚ] ι g) := by
  let f := Algebra.TensorProduct.map (AlgHom.id ℚ ℂ) ι
  have hf : Function.Injective f :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) ι.toLinearMap ι.injective
  let x := algebraMap ℂ (ℂ ⊗[ℚ] M) (τ g) - (1 : ℂ) ⊗ₜ[ℚ] g
  rw [spectrum.mem_iff]
  intro hu
  have hx : IsUnit (f x) := by
    unfold x
    rw [map_sub, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one ι]
    exact hu
  have hinj : Function.Injective (LinearMap.mulLeft ℂ x) := by
    intro a b hab
    apply hf
    apply hx.mul_right_inj.mp
    simpa only [map_mul] using congrArg f (show x * a = x * b from hab)
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp hinj 1
  let ev := AlgHom.liftEquiv ℚ ℂ M ℂ τ.toRatAlgHom
  have he : ev x = 0 := by
    unfold x ev
    rw [map_sub, AlgHom.commutes, AlgHom.liftEquiv_tmul, one_smul]
    exact sub_self _
  have he' := congrArg ev (show x * y = 1 from hy)
  rw [map_mul, he, zero_mul, map_one] at he'
  exact zero_ne_one he'

private theorem star_unit {n : ℕ} (a : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (h : IsUnit (algebraMap ℂ _ (conj z) - a)) :
    IsUnit (algebraMap ℂ _ z - a.map star) := by
  have hs : (starRingEnd ℂ).mapMatrix (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (conj z)) =
      algebraMap ℂ _ z := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.algebraMap_eq_diagonal, hij]
  have hu := h.map (starRingEnd ℂ).mapMatrix
  rw [map_sub, hs] at hu
  exact hu


private theorem norm_of_elliptic
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    (γ : D.rationalInvolution.similitudes) (hγ : IsElliptic D γ) (z : ℂ)
    (hz : z ∈ spectrum ℂ ((1 : ℂ) ⊗ₜ[ℚ] (D.rationalInvolution.underlyingUnit γ : A))) :
    Complex.normSq z = algebraMap ℚ ℝ (D.rationalInvolution.multiplier γ : ℚ) := by
  let a := (D.rationalInvolution.underlyingUnit γ : A)
  have hell := spectralEllipticity_of_isElliptic D C γ hγ
  have hroot (τ : E →+* ℝ) (w : ℂ) (hw : w ∈ spectrum ℂ (C.evaluation a τ)) :
      Complex.normSq w = algebraMap ℚ ℝ (D.rationalInvolution.multiplier γ : ℚ) := by
    apply hell τ w
    change w ∈ ((C.realMatrixEquiv D.totallyRealBasis ((1 : ℝ) ⊗ₜ[ℚ] a)) τ).charpoly.roots
    rw [HarrisSignatureCharts.realMatrixEquiv_one_tmul, Polynomial.mem_roots
      (Matrix.charpoly_monic _).ne_zero, ← Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact hw
  by_contra hn
  let e := C.complexMatrixEquiv D.totallyRealBasis
  rw [← AlgEquiv.spectrum_eq e, spectrum.mem_iff] at hz
  apply hz
  rw [Pi.isUnit_iff]
  intro τ
  change IsUnit (algebraMap ℂ _ z - C.complexMatrixEquiv D.totallyRealBasis
    ((1 : ℂ) ⊗ₜ[ℚ] a) τ)
  rw [HarrisSignatureCharts.complexMatrixEquiv_tmul, one_smul, one_smul, Prod.isUnit_iff]
  constructor
  · exact spectrum.notMem_iff.mp (fun h => hn (hroot τ z h))
  · apply star_unit
    apply spectrum.notMem_iff.mp
    intro h
    apply hn
    simpa using hroot τ (conj z) h

/-- The multiplier equation and ellipticity identify the restricted involution
with complex conjugation on the generator and thus on its field. -/
theorem virtualReferenceConjugation
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    (hD : D.IsDivision) (γ : D.rationalInvolution.similitudes) :
    VirtualReferenceConjugationStatement D C hD γ := by
  let := D.finite
  let := D.similitudeSubfieldField γ hD
  let := D.similitudeSubfieldBaseAlgebra γ
  let : NumberField (D.similitudeSubfield γ) := NumberField.of_module_finite K _
  have : IsSimpleRing A := D.simple
  intro hell τ x
  let j := D.similitudeSubfieldInvolution γ hD
  let a := (D.rationalInvolution.underlyingUnit γ : A)
  let g : D.similitudeSubfield γ := ⟨a, Algebra.self_mem_adjoin_singleton _ _⟩
  let ι := (D.similitudeSubfield γ).val.toRingHom.toRatAlgHom
  have hg : g ≠ 0 := by
    intro h
    exact (D.rationalInvolution.underlyingUnit γ).ne_zero (congrArg Subtype.val h)
  have hnorm := norm_of_elliptic D C γ hell (τ g) (embedding_mem_spectrum ι τ g)
  have hmult : g * j g = algebraMap ℚ _ (D.rationalInvolution.multiplier γ : ℚ) := by
    apply ι.injective
    rw [map_mul, ι.toRingHom.map_rat_algebraMap]
    exact (D.rationalInvolution.mem_similitudes_iff _).mp γ.property
  have hgen : τ (j g) = conj (τ g) := by
    apply mul_left_cancel₀ (show τ g ≠ 0 from (map_ne_zero_iff τ τ.injective).mpr hg)
    rw [← map_mul, hmult, τ.map_rat_algebraMap, Complex.mul_conj, hnorm]
    simp
  obtain ⟨x, hx⟩ := x
  change x ∈ Algebra.adjoin K ({a} : Set A) at hx
  change τ (j ⟨x, hx⟩) = conj (τ ⟨x, hx⟩)
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact hgen
  | algebraMap k =>
    change τ (j (algebraMap K (D.similitudeSubfield γ) k)) = _
    rw [show j (algebraMap K (D.similitudeSubfield γ) k) = _ from
      D.similitudeSubfieldInvolution_algebraMap γ hD k]
    exact embedding_cmConjugation E K (τ.comp (algebraMap K (D.similitudeSubfield γ))) k
  | add y z hy hz h'y h'z =>
    change τ (j (⟨y, hy⟩ + ⟨z, hz⟩)) = conj (τ (⟨y, hy⟩ + ⟨z, hz⟩))
    rw [j.map_add, map_add, h'y, h'z, map_add, map_add]
  | mul y z hy hz h'y h'z =>
    change τ (j (⟨y, hy⟩ * ⟨z, hz⟩)) = conj (τ (⟨y, hy⟩ * ⟨z, hz⟩))
    rw [j.map_mul, map_mul, h'y, h'z, map_mul, map_mul, mul_comm]

end Langlands.Shimura.PEL.KottwitzPointCount
