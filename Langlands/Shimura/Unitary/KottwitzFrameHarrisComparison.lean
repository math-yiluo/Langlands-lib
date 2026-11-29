import Langlands.Shimura.Unitary.KottwitzFramePolynomial
import Langlands.Shimura.Unitary.KottwitzHarrisComparison

/-! # The transported Kottwitz roots and the ordinary base-change parameters -/

noncomputable section

open NumberField Polynomial Function

namespace Langlands.Shimura.KottwitzDual

universe u v w uΩ

set_option autoImplicit false

section Frobenius

variable {S : Type u} [Fintype S] [DecidableEq S] {n : ℕ} {L : Type v} [Field L]
  (h : S × Bool → ℕ) (hsum : ∀ τ, h (τ, true) + h (τ, false) = n)
  (G : CMPerm S) (f : ℕ)
  (hGf : ∀ x, h (((G ^ f : CMPerm S) : Equiv.Perm (S × Bool)) x) = h x)
  {τ₀ : S}
  (hτ₀ : ∀ τ, τ ≠ τ₀ → h (τ, false) = 0 ∨ h (τ, false) = n)
  (hfix : ((G ^ f : CMPerm S) : Equiv.Perm (S × Bool)) (τ₀, true) = (τ₀, true))

omit [DecidableEq S] in
include hτ₀ hfix in
theorem kottwitzFrameFrobenius_torusElement_basis (s : Lˣ)
    (t : Lˣ × (S → Fin n → Lˣ)) (T : ∀ τ, Set.powersetCard (Fin n) (hodgeDegrees h τ)) :
    (kottwitzFrameFrobenius h hsum G f hGf s (torusElement t)).toLinearMap
        (kottwitzBasis n L (hodgeDegrees h) T) =
      ((s ^ (f * hodgeDim h) * (cocharPairing t (normCochar n G f (basisWeight T)))⁻¹ : Lˣ) :
        L) • kottwitzBasis n L (hodgeDegrees h) T := by
  let e := kottwitzV h hsum G f hGf s (torusElement t) (Multiplicative.ofAdd 1)
  let a := s ^ (f * hodgeDim h)
  let b := cocharPairing t (normCochar n G f (basisWeight T))
  let x := kottwitzBasis n L (hodgeDegrees h) T
  have hx : e x = ((a * b : Lˣ) : L) • x := by
    change kottwitzFrobenius h hsum G f hGf s (torusElement t) x = _
    simpa only [x, a, b, Units.val_mul, Units.val_pow_eq_pow_val] using
      kottwitzFrobenius_torusElement_basis h hsum G f hGf hτ₀ hfix s t T
  apply e.injective
  change e (e.symm ((a ^ 2) • x)) = e (((a * b⁻¹ : Lˣ) : L) • x)
  rw [e.apply_symm_apply, map_smul, hx, Units.smul_def, smul_smul, ← Units.val_mul]
  have ha : a ^ 2 = (a * b⁻¹) * (a * b) := calc
    a ^ 2 = (a * a) * (b⁻¹ * b) := by rw [inv_mul_cancel, mul_one, pow_two]
    _ = _ := by ac_rfl
  rw [ha]

include hτ₀ hfix in
/-- The normalized frame polynomial has the inverse torus weights and the same
positive Tate factor. -/
theorem kottwitzFrameCharpoly_harris (h₀ : h (τ₀, false) = 1) (s : Lˣ)
    (t : Lˣ × (S → Fin n → Lˣ)) :
    kottwitzFrameCharpoly h hsum G f hGf s (torusElement t) =
      ∏ j : Fin n, (X - C ((s ^ (f * hodgeDim h) *
        ((cocharPairing t (normCochar n G f (harrisBaseWeight h τ₀))) *
          (cocharPairing t (normCochar n G f (posCochar τ₀ j))))⁻¹ : Lˣ) : L)) := by
  let d (T : ∀ τ, Set.powersetCard (Fin n) (hodgeDegrees h τ)) : L :=
    ((s ^ (f * hodgeDim h) * (cocharPairing t (normCochar n G f (basisWeight T)))⁻¹ : Lˣ) : L)
  have hd := charpoly_toMatrix_eq_prod (kottwitzBasis n L (hodgeDegrees h))
    (kottwitzFrameFrobenius h hsum G f hGf s (torusElement t)).toLinearMap d
    (kottwitzFrameFrobenius_torusElement_basis h hsum G f hGf hτ₀ hfix s t)
  calc
    kottwitzFrameCharpoly h hsum G f hGf s (torusElement t) = ∏ T, (X - C (d T)) := by
      unfold kottwitzFrameCharpoly
      convert hd
    _ = _ := by
      refine Fintype.prod_bijective (harrisIndex h₀) (harrisIndex_bijective h₀ hτ₀) _ _ fun T => ?_
      dsimp only [d]
      rw [basisWeight_eq_harris h₀ hτ₀ T, normCochar_add, cocharPairing_add]

end Frobenius

section Local

open KottwitzUnramified Langlands.Global.AdelicFunctoriality

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {σ : SecondKindInvolution E K A} {n : ℕ} {p : ℕ} [Fact p.Prime]
  (θ : ℂ →+* PadicAlgCl p) {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)
  (c : UnramifiedChart σ (rationalPrimePlace p) n) (H : HarrisSignatureCharts σ n Φ)

variable [DecidableEq (E →+* ℝ)]

/-- The roots of the frame polynomial from the ordinary base-change
parameter, counted with multiplicity, using the Frobenius period of the
Hodge function. -/
def harrisFrameFrobeniusRoot {Ω : Type uΩ} [Field Ω]
    (s : SqrtPrime (rationalPrimePlace p) Ω) (ξ : c.torus →* Ωˣ)
    (t : Ωˣ × ((E →+* ℝ) → Fin n → Ωˣ)) (j : Fin n) : Ωˣ :=
  let f := localDegree p θ H.hodgeFunction
  let h := cmHodge hΦ H.hodgeFunction
  let v := harrisPlace p θ (Φ H.distinguished)
  s.1 ^ (f * hodgeDim h) *
    (cocharPairing t (normCochar n (frobeniusCMPerm hΦ θ) f (harrisBaseWeight h H.distinguished)) *
      c.positionValue s ξ v j ^ (f / inertiaDegree v))⁻¹

/-- Characteristic polynomial comparison in Harris's signature using the
ordinary spherical parameter and the Frobenius period of the Hodge function. -/
theorem kottwitzFramePolynomialOf_harrisCharts (hn : 3 ≤ n)
    (hper : minimalPeriod (frobeniusPerm K p θ) (Φ H.distinguished) =
      inertiaDegree (harrisPlace p θ (Φ H.distinguished)))
    (horb : ∀ j : K →+* ℂ, harrisPlace p θ j = harrisPlace p θ (Φ H.distinguished) ↔
      ∃ r : ℕ, (frobeniusPerm K p θ ^ r) (Φ H.distinguished) = j)
    {Ω : Type uΩ} [Field Ω] (s : SqrtPrime (rationalPrimePlace p) Ω) (ξ : c.torus →* Ωˣ)
    (t : Ωˣ × ((E →+* ℝ) → Fin n → Ωˣ)) (ht : IsNormalizedLift c θ (Φ := Φ) s ξ t) :
    kottwitzFramePolynomialOf θ hΦ H.hodgeFunction (harrisCharts_hodgeFunction_add_conjugate hΦ H)
        s.1 t = ∏ j : Fin n, (X - C (harrisFrameFrobeniusRoot θ hΦ c H s ξ t j : Ω)) := by
  let h := cmHodge hΦ H.hodgeFunction
  let f := localDegree p θ H.hodgeFunction
  let g := frobeniusCMPerm hΦ θ
  have h₀ : H.hodgeFunction (ComplexEmbedding.conjugate (Φ H.distinguished)) = 1 := by
    rw [harrisCharts_hodgeFunction_conjugate_section hΦ H, ite_eq_left rfl]
  have hτ : ∀ τ, τ ≠ H.distinguished →
      H.hodgeFunction (ComplexEmbedding.conjugate (Φ τ)) = 0 ∨
      H.hodgeFunction (ComplexEmbedding.conjugate (Φ τ)) = n := by
    intro τ hτ
    left
    rw [harrisCharts_hodgeFunction_conjugate_section hΦ H, ite_eq_right hτ]
  have hf := frobeniusPerm_pow_localDegree_harris hΦ θ hn H.hodgeFunction
    (harrisCharts_hodgeFunction_add_conjugate hΦ H) h₀ hτ
  have hfix : ((g ^ f : CMPerm (E →+* ℝ)) : Equiv.Perm _) (H.distinguished, true) =
      (H.distinguished, true) := by
    rw [frobeniusCMPerm_pow_apply_eq_iff]
    exact hf
  have h₀' : h (H.distinguished, false) = 1 := by
    change cmHodge hΦ H.hodgeFunction (H.distinguished, false) = 1
    rw [cmHodge, cmFactorEmbeddingEquiv_apply]
    exact h₀
  have hτ' : ∀ τ, τ ≠ H.distinguished → h (τ, false) = 0 ∨ h (τ, false) = n := by
    intro τ hτ'
    dsimp only [h]
    rw [cmHodge, cmFactorEmbeddingEquiv_apply]
    exact hτ τ hτ'
  unfold kottwitzFramePolynomialOf
  rw [kottwitzFrameCharpoly_harris h _ g f _ hτ' hfix h₀' s.1 t]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold harrisFrameFrobeniusRoot
  rw [cocharPairing_normCochar_posCochar_harris hΦ θ c s ξ t ht hf hper horb
    (hodgeOrbitDegree_pos _ _) j]

end Local

end Langlands.Shimura.KottwitzDual
