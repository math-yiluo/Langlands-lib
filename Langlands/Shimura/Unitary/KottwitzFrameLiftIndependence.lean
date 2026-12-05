import Langlands.Shimura.Unitary.KottwitzFramePolynomial
import Langlands.Shimura.Unitary.KottwitzFrobeniusOrbits

/-!
# Independence of the right-frame Kottwitz polynomial from the dual torus lift

The right-frame Frobenius operator is a scalar times the inverse of the
ordinary Kottwitz operator. Twisted conjugacy preserves its characteristic
polynomial. At an unramified prime, any two normalized lifts of a fixed
principal-series character give twisted-conjugate parameters.
-/

noncomputable section

open NumberField

namespace Langlands.Shimura.KottwitzDual

universe u v w uL uV uΩ

section Frobenius

variable {S : Type u} [Fintype S] {n : ℕ} {L : Type v} [Field L]
  (h : S × Bool → ℕ) (hsum : ∀ τ, h (τ, true) + h (τ, false) = n)
  (G : CMPerm S) (f : ℕ)
  (hGf : ∀ x, h (((G ^ f : CMPerm S) : Equiv.Perm (S × Bool)) x) = h x)

/-- In the right-frame convention, twisted-conjugate dual group elements
give the same characteristic polynomial. -/
theorem kottwitzFrameCharpoly_twistedConj (s : Lˣ) (x y : DualGroup S n L) :
    kottwitzFrameCharpoly h hsum G f hGf s (y * x * ((dualAction S n L G) y)⁻¹) =
      kottwitzFrameCharpoly h hsum G f hGf s x := by
  classical
  have hconj : frobeniusElement G f (y * x * ((dualAction S n L G) y)⁻¹) =
      SemidirectProduct.inl y * frobeniusElement G f x * (SemidirectProduct.inl y)⁻¹ := by
    rw [frobeniusElement, frobeniusElement, frobNorm_twistedConj]
    have hfrob : LGroup.frob (n := n) (L := L) (G ^ f) * (SemidirectProduct.inl y)⁻¹ =
        SemidirectProduct.inl ((dualAction S n L G ^ f) y)⁻¹ * LGroup.frob (G ^ f) := by
      have h1 := frob_pow_mul_inl (G ^ f) 1 y⁻¹
      simp only [pow_one] at h1
      rw [← map_pow (dualAction S n L) G f, ← map_inv, h1, map_inv]
    rw [map_mul, map_mul, mul_assoc (SemidirectProduct.inl y * _), ← hfrob]
    group
  let R := kottwitzRep h hsum (G ^ f) hGf (SemidirectProduct.inl y)
  let T := kottwitzRep h hsum (G ^ f) hGf (frobeniusElement G f x)
  have hR : (kottwitzRep h hsum (G ^ f) hGf
      (frobeniusElement G f (y * x * ((dualAction S n L G) y)⁻¹))).symm =
      R * T.symm * R.symm := by
    change (kottwitzRep h hsum (G ^ f) hGf (frobeniusElement G f _))⁻¹ = R * T⁻¹ * R⁻¹
    rw [hconj, map_mul, map_mul, map_inv]
    change (R * T * R⁻¹)⁻¹ = R * T⁻¹ * R⁻¹
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  have hF : (kottwitzFrameFrobenius h hsum G f hGf s
      (y * x * ((dualAction S n L G) y)⁻¹)).toLinearMap =
      R.toLinearMap ∘ₗ (kottwitzFrameFrobenius h hsum G f hGf s x).toLinearMap ∘ₗ
        R.symm.toLinearMap := by
    rw [kottwitzFrameFrobenius_eq, kottwitzFrameFrobenius_eq, hR]
    refine LinearMap.ext fun z => ?_
    simp only [LinearMap.smul_apply, LinearEquiv.coe_coe, LinearEquiv.mul_apply,
      LinearMap.comp_apply, map_smul]
    rfl
  rw [kottwitzFrameCharpoly, kottwitzFrameCharpoly, hF, charpoly_toMatrix_conj]

end Frobenius

section Lifts

open KottwitzUnramified Langlands.Global.AdelicFunctoriality

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {σ : SecondKindInvolution E K A} {n : ℕ} {p : ℕ} [Fact p.Prime]
  {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
  {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}

/-- The polynomial for a fixed principal-series character is independent of
its normalized lift at a prime unramified in the CM field. -/
theorem kottwitzFramePolynomialOf_eq_of_isNormalizedLift {Ω : Type uΩ}
    [Field Ω] [IsAlgClosed Ω] (hunram : IsUnramifiedAt (rationalPrimePlace p) K)
    (nfun : (K →+* ℂ) → ℕ) (hconj : ∀ i, nfun i + nfun (ComplexEmbedding.conjugate i) = n)
    {s : SqrtPrime (rationalPrimePlace p) Ω} {ξ : c.torus →* Ωˣ}
    {t t' : Ωˣ × ((E →+* ℝ) → Fin n → Ωˣ)}
    (ht : IsNormalizedLift c θ (Φ := Φ) s ξ t) (ht' : IsNormalizedLift c θ (Φ := Φ) s ξ t') :
    kottwitzFramePolynomialOf θ hΦ nfun hconj s.1 t' =
      kottwitzFramePolynomialOf θ hΦ nfun hconj s.1 t := by
  obtain ⟨y, hy⟩ := exists_torusElement_eq_twistedConj (frobeniusCMPerm hΦ θ) t t'
    fun a ha => by
      obtain ⟨m, rfl⟩ := frobeniusInvariantsRational_of_isUnramifiedAt p θ hΦ n hunram a ha
      rw [ht m, ht' m]
  rw [kottwitzFramePolynomialOf, kottwitzFramePolynomialOf, hy, kottwitzFrameCharpoly_twistedConj]

variable [Module.Finite ℚ A] {L : Type uL} [Field L]
  {π : SmoothRep.{uL, w, uV} L (LocalPoints σ (rationalPrimePlace p))}
  {nfun : (K →+* ℂ) → ℕ} {hconj : ∀ i, nfun i + nfun (ComplexEmbedding.conjugate i) = n}
  {Ω : Type uΩ} [Field Ω] [Algebra L Ω]

/-- Over an algebraically closed field, the polynomial may be calculated using
every normalized lift of the chosen principal-series parameter. -/
theorem isKottwitzFramePolynomialOver_iff_forall_lifts [IsAlgClosed Ω]
    (hunram : IsUnramifiedAt (rationalPrimePlace p) K)
    (s : SqrtPrime (rationalPrimePlace p) Ω) (P : Polynomial Ω) :
    IsKottwitzFramePolynomialOver θ hΦ nfun hconj c π Ω s P ↔
      ∃ ξ, c.HasPrincipalSeriesParameter π ξ ∧
        ∀ t, IsNormalizedLift c θ (Φ := Φ) s ξ t →
          P = kottwitzFramePolynomialOf θ hΦ nfun hconj s.1 t := by
  constructor
  · rintro ⟨ξ, t, hξ, ht, rfl⟩
    exact ⟨ξ, hξ, fun t' ht' =>
      kottwitzFramePolynomialOf_eq_of_isNormalizedLift hunram nfun hconj ht' ht⟩
  · rintro ⟨ξ, hξ, hP⟩
    obtain ⟨t, ht⟩ := exists_isNormalizedLift (c := c) (embeddingCochar_injective p θ hΦ n) s ξ
    exact ⟨ξ, t, hξ, ht, hP t ht⟩

/-- The right-frame relation does not depend on the square root used to
normalize the parameter. -/
theorem isKottwitzFramePolynomialOver_iff_of_sqrtPrime
    (s s' : SqrtPrime (rationalPrimePlace p) Ω) (P : Polynomial Ω) :
    IsKottwitzFramePolynomialOver θ hΦ nfun hconj c π Ω s P ↔
      IsKottwitzFramePolynomialOver θ hΦ nfun hconj c π Ω s' P := by
  rcases SqrtPrime.eq_or_eq_neg s s' with rfl | rfl
  · rfl
  · refine ⟨IsKottwitzFramePolynomialOver.neg, fun hP => ?_⟩
    simpa only [SqrtPrime.neg_neg] using hP.neg

end Lifts

end Langlands.Shimura.KottwitzDual
