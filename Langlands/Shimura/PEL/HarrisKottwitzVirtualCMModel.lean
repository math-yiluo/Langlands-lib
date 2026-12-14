import Langlands.AbelianScheme.CMTypeTrait
import Langlands.Shimura.PEL.HarrisKottwitzVirtualPrimeMultiplicity
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTatePowerProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateNormProof
import Langlands.Global.Arithmetic.HarrisProposition48MackeyCMProof

/-! # CM model for the regular virtual field -/

open NumberField IsDedekindDomain Langlands.Global Langlands.AbelianScheme IsLocalRing
open scoped TensorProduct

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.PEL.KottwitzPointCount

open KottwitzLocal
open private Langlands.Global.CMRealization.isCMField_of_common_conjugate from
  Langlands.Global.Arithmetic.HarrisProposition48MackeyCMProof

/-- A CM model for the Weil factor of a power of `g`, together with the
prime-to-`p` correction and the exponent comparing the two Frobenius actions. -/
structure VirtualCMModel {M : Type} [Field M] [NumberField M] [IsCMField M]
    {p : ℕ} [Fact p.Prime] (θ : ℂ ≃+* PadicAlgCl p) (r : ℕ) (g : M) where
  Φ : Langlands.Global.CMType M
  trait : CMTypeTrait θ Φ
  s : ℕ
  positive : 0 < s
  π : 𝓞 M
  unit : Mˣ
  power : g ^ s = (π : M) * (unit : M)
  weil : (π : M) * IsCMField.complexConj M π = (p : M) ^ (r * s)
  local_unit : ∀ v : HeightOneSpectrum (𝓞 M), v.valuation M (p : M) ≠ 1 →
    v.valuation M (unit : M) = 1
  denominator : ∃ d : ℕ, d.Coprime p ∧ IsIntegral ℤ ((d : M) * (unit : M)) ∧
    IsIntegral ℤ ((d : M) * (↑(unit⁻¹) : M))
  b : ℕ
  d : ℕ
  b_pos : 0 < b
  d_pos : 0 < d
  card : p ^ b = Nat.card (ResidueField trait.R)
  frobenius : trait.specialAction (π ^ (b * d)) = fieldFrobenius trait.special ^ (r * s * d)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {Ψ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Ψ)
    (hD : D.IsDivision) {p : ℕ} [Fact p.Prime] {r : ℕ} (U : FrobeniusExtension.{0} p r)
    (γ : D.rationalInvolution.similitudes)

local notation "S" => (D.similitudeSubfield γ)

include C hD in
theorem virtualFieldCM (hell : IsElliptic D γ) :
    letI := D.finite
    letI := D.similitudeSubfieldField γ hD
    letI := D.similitudeSubfieldBaseAlgebra γ
    letI : NumberField S := NumberField.of_module_finite K _
    IsCMField S := by
  let := D.finite
  let := D.similitudeSubfieldField γ hD
  let := D.similitudeSubfieldBaseAlgebra γ
  let : NumberField S := NumberField.of_module_finite K _
  let : IsTotallyComplex S := isTotallyComplex_of_algebra K S
  apply Langlands.Global.CMRealization.isCMField_of_common_conjugate S
  exact fun x => ⟨D.similitudeSubfieldInvolution γ hD x,
    fun τ => virtualReferenceConjugation D C hD γ hell τ x⟩

private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

private theorem model_of_norm {M : Type} [Field M] [NumberField M] [IsCMField M]
    (θ : ℂ ≃+* PadicAlgCl p) (g : M) (s : ℕ) (hrs : 0 < r * s) (hs : 0 < s)
    (x : 𝓞 M) (t : Mˣ) (hpow : g ^ s = (x : M) * (t : M))
    (hxx : (x : M) * IsCMField.complexConj M x = (p : M) ^ (r * s))
    (hw : ∀ τ : M →+* ℂ, Langlands.AbelianVariety.IsWeilQNumber (p ^ (r * s)) (τ x))
    (ht : ∀ v : HeightOneSpectrum (𝓞 M), v.valuation M (p : M) ≠ 1 → v.valuation M (t : M) = 1)
    (hden : ∃ d : ℕ, d.Coprime p ∧ IsIntegral ℤ ((d : M) * (t : M)) ∧
      IsIntegral ℤ ((d : M) * (↑(t⁻¹) : M)))
    (alg : Algebra ℚ M) (z : U.field.Carrier ⊗[ℚ] M)
    (hz : ((List.range r).map fun i => AlgebraInvolution.changeCoefficients
      ((U.frobenius.restrictScalars ℚ) ^ i).toAlgHom z).prod = (1 : U.field.Carrier) ⊗ₜ[ℚ] g) :
    Nonempty (VirtualCMModel θ r g) := by
  have he : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst alg
  let σ : M →+* ℂ := Classical.choice inferInstance
  obtain ⟨Φ, hv⟩ := exists_cmType_of_cyclic θ.toRingHom U g z hz s hrs x t hpow hxx ht
  obtain ⟨T⟩ := CM.nonempty_trait θ Φ
  obtain ⟨b, d, hb, hd, hq, hf⟩ := T.exists_frobenius_power (r * s) x σ (hw σ) hv
  exact ⟨⟨Φ, T, s, hs, x, t, hpow, hxx, ht, hden, b, d, hb, hd, hq, hf⟩⟩

include C hD in
/-- The rational conditions alone provide a model with a common power of
Frobenius. The auxiliary norm witness supplies integral CM multiplicities. -/
theorem nonempty_virtualCMModel (θ : ℂ ≃+* PadicAlgCl p)
    (h : VirtualReferenceConditions (D := D) U γ) :
    letI := D.finite
    letI := D.similitudeSubfieldField γ hD
    letI := D.similitudeSubfieldBaseAlgebra γ
    letI : NumberField S := NumberField.of_module_finite K _
    letI := virtualFieldCM D C hD γ h.2.1
    let g : S := ⟨(D.rationalInvolution.underlyingUnit γ : A), Algebra.self_mem_adjoin_singleton _ _⟩
    Nonempty (VirtualCMModel θ r g) := by
  let := D.finite
  let := D.similitudeSubfieldField γ hD
  let := D.similitudeSubfieldBaseAlgebra γ
  let : NumberField S := NumberField.of_module_finite K _
  let := virtualFieldCM D C hD γ h.2.1
  let g : S := ⟨(D.rationalInvolution.underlyingUnit γ : A), Algebra.self_mem_adjoin_singleton _ _⟩
  obtain ⟨s, π, t, hs, hpow, he, hi, hw, ht, hden⟩ := virtualReferencePower D C hD U γ h
  let x : 𝓞 S := ⟨π, hi⟩
  let σ : S →+* ℂ := Classical.choice inferInstance
  have hcx : IsCMField.complexConj S (π : S) = D.similitudeSubfieldInvolution γ hD π := by
    apply σ.injective
    rw [IsCMField.complexEmbedding_complexConj, virtualReferenceConjugation D C hD γ h.2.1]
  have hxx : (x : S) * IsCMField.complexConj S x = (p : S) ^ (r * s) := by
    change (π : S) * IsCMField.complexConj S π = _
    rwa [hcx]
  obtain ⟨δ, _, hmatch⟩ := h.2.2.2.2
  obtain ⟨z, hz⟩ := virtualRegularFieldNorm D U (KottwitzTriple.mk (D := D) (p := p) γ 1 δ)
    hD h.2.2.1 hmatch
  exact model_of_norm U θ g s (Nat.mul_pos h.1 hs) hs x t hpow hxx hw ht hden
    (D.similitudeSubfield γ).algebra' z hz

end Langlands.Shimura.PEL.KottwitzPointCount
