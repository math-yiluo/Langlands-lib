import Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction
import Langlands.Shimura.PEL.HarrisKottwitzStableClassEnumeration
import Langlands.Shimura.Unitary.SignatureSimilitudeFrame

/-! # Non-elliptic stable classes of the Harris group are single real classes -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Matrix Polynomial
open Langlands.TraceFormula
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- The matrix of a Harris point at a real place is a similitude of the Hermitian form
of that place, with the multiplier of the point. -/
theorem conjTranspose_pointMatrices_similitude (γ : G) (τ : E →+* ℝ) :
    (pointMatrices D C γ τ)ᴴ * signatureMatrix n (if τ = C.distinguished then n - 1 else n) *
        pointMatrices D C γ τ =
      (((multiplier σ γ : ℝˣ) : ℝ) : ℂ) •
        signatureMatrix n (if τ = C.distinguished then n - 1 else n) :=
  conjTranspose_mul_signature_mul_of_similitude
    (congrFun (pointMatrices_similitude D C γ) τ) (multiplier σ γ).ne_zero

/-- At a real place other than the distinguished one the form is definite, so every
eigenvalue of a semisimple point there has squared modulus the multiplier. -/
theorem normSq_eq_multiplier_of_ne_distinguished {γ : G} (hγ : IsSemisimple D C γ)
    {τ : E →+* ℝ} (hτ : τ ≠ C.distinguished) {z : ℂ}
    (hz : z ∈ (pointMatrices D C γ τ).charpoly.roots) :
    Complex.normSq z = ((multiplier σ γ : ℝˣ) : ℝ) := by
  obtain ⟨U, d, hU⟩ := exists_eigenframe_of_isSemisimple _ (hγ τ)
  obtain ⟨i, rfl⟩ := exists_eq_of_mem_charpoly_roots U hU hz
  have hA := conjTranspose_pointMatrices_similitude D C γ τ
  rw [ite_eq_right hτ] at hA
  exact normSq_eq_of_definite le_rfl hA U hU i

/-- A semisimple point that is not elliptic has, at the distinguished place, an
eigenvalue whose squared modulus is not the multiplier. -/
theorem exists_root_distinguished_of_not_isElliptic {γ : G} (hγ : IsSemisimple D C γ)
    (he : ¬ IsElliptic D C γ) :
    ∃ z ∈ (pointMatrices D C γ C.distinguished).charpoly.roots,
      Complex.normSq z ≠ ((multiplier σ γ : ℝˣ) : ℝ) := by
  simp only [IsElliptic, not_forall] at he
  obtain ⟨τ, z, hz, hzc⟩ := he
  by_cases hτ : τ = C.distinguished
  · subst hτ
    exact ⟨z, hz, hzc⟩
  · exact absurd (normSq_eq_multiplier_of_ne_distinguished D C hγ hτ hz) hzc

/-- **Single class.** A point stably conjugate to a non-elliptic semisimple point is
conjugate to it in the real group. -/
theorem isConj_of_isStablyConjugate_of_not_isElliptic {γ δ : G} (hγ : IsSemisimple D C γ)
    (he : ¬ IsElliptic D C γ) (h : IsStablyConjugate D γ δ) : IsConj γ δ := by
  apply isConj_of_placewise_signatureUnitary D C
  intro τ
  obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_pointMatrixUnitAt_of_isStablyConjugate D C h τ)
  have hg' : SemiconjBy (g : Matrix (Fin n) (Fin n) ℂ) (pointMatrices D C γ τ)
      (pointMatrices D C δ τ) := by
    have h1 := congrArg Units.val (mul_inv_eq_iff_eq_mul.mp hg)
    simpa [SemiconjBy] using h1
  have hν : multiplier σ γ = multiplier σ δ := multiplier_eq_of_isStablyConjugate D h
  have hA := conjTranspose_pointMatrices_similitude D C γ τ
  have hB := conjTranspose_pointMatrices_similitude D C δ τ
  rw [← hν] at hB
  refine exists_signatureUnitary_semiconj ?_ (multiplier σ γ).ne_zero hA hB (hγ τ) g hg' ?_
  · split_ifs <;> omega
  · by_cases hτ : τ = C.distinguished
    · subst hτ
      exact Or.inr (exists_root_distinguished_of_not_isElliptic D C hγ he)
    · left
      rw [ite_eq_right hτ]

variable [Module.Finite ℚ A]

/-- At a regular semisimple point that is not elliptic, the vanishing of the stable
orbital integrals gives the vanishing of the orbital integral for every choice of
orbital measures: the stable class is a single real class. -/
theorem orbitalIntegral_eq_zero_of_isRegularSemisimple {μ : Measure G₁} {f : G → ℂ}
    (hf : HasRegularNonEllipticVanishing D C μ f) {γ : G}
    (hγ : IsRegularSemisimple D C γ) (he : ¬ IsElliptic D C γ) {c : ℝ} (hc : 0 < c)
    (O : OrbitalMeasures D C μ γ c) :
    orbitalIntegral (normalized σ γ) O.quotient (orbitalTest D γ f) = 0 := by
  have hss : IsSemisimple D C γ := IsRegularSemisimple.isSemisimple D C hγ
  let M : StableClassMeasures D C μ γ :=
    { densityScale := c
      densityScale_pos := hc
      size := 1
      representatives := fun _ => γ
      semisimple := fun _ => hss
      inStableClass := fun _ => IsConj.refl _
      distinct := fun i j hij => absurd (Subsingleton.elim i j) hij
      exhaustive := fun δ hδ =>
        ⟨0, isConj_of_isStablyConjugate_of_not_isElliptic D C hss he hδ⟩
      orbital := fun _ => O
      compactForm := fun h => absurd h he }
  have h0 : ∑ _i : Fin 1, centralizerSign D C γ *
      orbitalIntegral (normalized σ γ) O.quotient (orbitalTest D γ f) = 0 := hf γ hγ he M
  rw [Fin.sum_univ_one] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · exfalso
    unfold centralizerSign at h
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) h
  · exact h

end Langlands.Shimura.KottwitzReal
