import Langlands.Shimura.Unitary.KottwitzFrameHarrisCMComparison
import Langlands.Shimura.Unitary.HarrisCMCentralFrameWeight
import Langlands.Shimura.Unitary.KottwitzFrameLiftIndependence
import Langlands.Shimura.Unitary.KottwitzBaseChange

/-! # Complex roots of the Harris CM right-frame polynomial

At a prime unramified in the CM field, the right-frame Kottwitz polynomial of an
admissible representation `π` with the Harris CM charts is, after an embedding
`ι : L̄ → ℂ`, the product of the factors `X - √p^{f(n-1)} (z t_k)⁻¹`, where `t_k` runs
over the complex base-change parameter of `π` at the distinguished place and `z` is the
scalar by which the common central cocharacter point acts. -/

noncomputable section

open NumberField

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzDual

open Langlands.Global AdelicFunctoriality KottwitzUnramified

section PositionValue

variable {E K A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {σ : SecondKindInvolution E K A} {p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}
  (c : UnramifiedChart σ p n)

/-- Position values are compatible with a field embedding carrying the square roots of
`p` to each other. -/
theorem positionValue_unitsMap {Ω Ω' : Type*} [Field Ω] [Field Ω'] (ι : Ω →+* Ω')
    (s : SqrtPrime p Ω) (s' : SqrtPrime p Ω') (hs : s'.1 = Units.map ι.toMonoidHom s.1)
    (ξ : c.torus →* Ωˣ) (w : FinitePlacesAbove K p) (k : Fin n) :
    c.positionValue s' ((Units.map ι.toMonoidHom).comp ξ) w k =
      Units.map ι.toMonoidHom (c.positionValue s ξ w k) := by
  simp only [UnramifiedChart.positionValue, MonoidHom.comp_apply, map_mul, map_zpow, hs]

/-- Base-change parameters are compatible with a field embedding carrying the square roots
of `p` to each other. -/
theorem baseChangeParameter_unitsMap {Ω Ω' : Type*} [Field Ω] [Field Ω'] (ι : Ω →+* Ω')
    (s : SqrtPrime p Ω) (s' : SqrtPrime p Ω') (hs : s'.1 = Units.map ι.toMonoidHom s.1)
    (ξ : c.torus →* Ωˣ) (w : FinitePlacesAbove K p) :
    c.baseChangeParameter s' ((Units.map ι.toMonoidHom).comp ξ) w =
      (c.baseChangeParameter s ξ w).map (Units.map ι.toMonoidHom) := by
  rw [UnramifiedChart.baseChangeParameter, UnramifiedChart.baseChangeParameter, symOfFn_map]
  congr 1
  funext k
  exact positionValue_unitsMap c ι s s' hs ξ w k

end PositionValue

section HarrisCM

variable {E F A L : Type}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
  [Algebra L F] {τ₀ : L →+* ℂ} {n : ℕ}
  {σ : SecondKindInvolution E F A}
  (C : HarrisSignatureCharts σ n (harrisCMSection E (algebraMap L F) τ₀))

local notation "Φ" => harrisCMSection E (algebraMap L F) τ₀
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀

variable {p : ℕ} [Fact p.Prime] (θ : ℂ →+* PadicAlgCl p)
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A] (c : UnramifiedChart σ (rationalPrimePlace p) n)

/-- Given a square root of `p` in `Ω`, either it or its negative maps under `ι : Ω → ℂ`
to the positive square root. -/
theorem exists_sqrtPrime_unitsMap_eq_complexSqrtPrime {Ω : Type*} [Field Ω] (ι : Ω →+* ℂ)
    (s : SqrtPrime (rationalPrimePlace p) Ω) :
    ∃ s' : SqrtPrime (rationalPrimePlace p) Ω,
      (complexSqrtPrime (rationalPrimePlace p)).1 = Units.map ι.toMonoidHom s'.1 := by
  have h2 : ((Units.map ι.toMonoidHom s.1 : ℂˣ) : ℂ) ^ 2 =
      ((complexSqrtPrime (rationalPrimePlace p)).1 : ℂ) ^ 2 := by
    rw [(complexSqrtPrime (rationalPrimePlace p)).2]
    change ι (s.1 : Ω) ^ 2 = _
    rw [← map_pow, s.2, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
  · exact ⟨s, Units.ext h.symm⟩
  · refine ⟨s.neg, Units.ext ?_⟩
    change _ = ι ((-s.1 : Ωˣ) : Ω)
    rw [Units.val_neg, map_neg, ← neg_eq_iff_eq_neg.2 h]
    rfl

open Classical in
/-- **Complex roots of the Harris CM right-frame polynomial.** Let `P` over `L'` be a
right-frame Kottwitz polynomial of `π` for the Harris charts at a prime `p` unramified in
`F`, and `ι : L̄' → ℂ`. Suppose every principal-series parameter `ξ` of `π` gives the scalar
`z = ι(ξ(m(p)))` on the common central cocharacter point `m(p)` and the complex base-change
parameter `e` at the distinguished place `v`. Then the complex roots of `P` are the numbers
`√p^{f(n-1)} z⁻¹ t⁻¹` for `t` in `e`, where `√p` is positive and `f` is the inertia degree
of `v`. -/
theorem roots_map_kottwitzFramePolynomial_harrisCM
    (hrank : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (hunr : IsUnramifiedAt (rationalPrimePlace p) F)
    {L' : Type*} [Field L'] {π : SmoothRep L' (LocalPoints σ (rationalPrimePlace p))}
    (ι : AlgebraicClosure L' →+* ℂ)
    (m : localCocharacters E F (rationalPrimePlace p) n)
    (hm : embeddingCochar θ Φ m =
      normCochar n (frobeniusCMPerm hΦ θ) (localDegree p θ C.hodgeFunction)
        (harrisCMCentralWeight (E →+* ℝ) n))
    (z : ℂ)
    (hz : ∀ ξ : c.torus →* (AlgebraicClosure L')ˣ, c.HasPrincipalSeriesParameter π ξ →
      ι ((ξ (c.cocharPoint m) : (AlgebraicClosure L')ˣ) : AlgebraicClosure L') = z)
    (e : Langlands.Unramified.Eigenvalues n)
    (he : ∀ ξ : c.torus →* (AlgebraicClosure L')ˣ, c.HasPrincipalSeriesParameter π ξ →
      c.baseChangeEigenvalues ((Units.map ι.toMonoidHom).comp ξ)
        (harrisPlace p θ (Φ C.distinguished)) = e)
    (sq : SqrtPrime (rationalPrimePlace p) (AlgebraicClosure L')) (P : Polynomial L')
    (hP : IsKottwitzFramePolynomial θ hΦ C.hodgeFunction
      (harrisCharts_hodgeFunction_add_conjugate hΦ C) c π sq P) :
    (P.map (ι.comp (algebraMap L' (AlgebraicClosure L')))).roots =
      (e : Multiset ℂˣ).map fun t : ℂˣ =>
        ((complexSqrtPrime (rationalPrimePlace p)).1 : ℂ) ^
            (inertiaDegree (harrisPlace p θ (Φ C.distinguished)) * (n - 1)) * z⁻¹ *
          ((t⁻¹ : ℂˣ) : ℂ) := by
  classical
  obtain ⟨sq', hsq'⟩ := exists_sqrtPrime_unitsMap_eq_complexSqrtPrime ι sq
  have hP' := (isKottwitzFramePolynomialOver_iff_of_sqrtPrime sq sq' _).1 hP
  obtain ⟨ξ, t, hξ, ht, hPt⟩ := hP'
  have hcomp := kottwitzFramePolynomialOf_harrisCMCharts C θ c hrank hunr sq' ξ t ht
  dsimp only at hcomp
  rw [hcomp] at hPt
  have hcp : cocharPairing t (normCochar n (frobeniusCMPerm hΦ θ)
      (inertiaDegree (harrisPlace p θ (Φ C.distinguished)))
        (harrisBaseWeight (cmHodge hΦ C.hodgeFunction) C.distinguished)) =
      ξ (c.cocharPoint m) := by
    rw [harrisBaseWeight_eq_harrisCMCentralWeight C,
      ← localDegree_eq_inertiaDegree_harrisCM C θ hrank hunr]
    exact cocharPairing_norm_harrisCMCentralWeight_eq θ c sq' ξ t ht _ m hm
  have hroots : ∀ g : Fin n → ℂ, (∏ j : Fin n, (Polynomial.X - Polynomial.C (g j))).roots =
      Finset.univ.val.map g := by
    intro g
    rw [Finset.prod_eq_multiset_prod,
      show (fun j => Polynomial.X - Polynomial.C (g j)) =
        (fun a => Polynomial.X - Polynomial.C a) ∘ g from rfl,
      ← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C]
  rw [← Polynomial.map_map, hPt, Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [hroots, ← he ξ hξ, UnramifiedChart.baseChangeEigenvalues,
    baseChangeParameter_unitsMap c ι sq' _ hsq', UnramifiedChart.baseChangeParameter,
    symOfFn_map, symOfFn]
  change _ = ((List.ofFn _ : List ℂˣ) : Multiset ℂˣ).map _
  rw [← Fin.univ_val_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun k _ => ?_
  have hsqι : ι ((sq'.1 : AlgebraicClosure L')) =
      ((complexSqrtPrime (rationalPrimePlace p)).1 : ℂ) := by
    rw [hsq']
    rfl
  rw [hcp]
  simp only [Function.comp_apply, Units.val_inv_eq_inv_val, Units.val_mul,
    Units.val_pow_eq_pow_val, map_inv₀, map_mul, map_pow, hz ξ hξ, hsqι, mul_inv, mul_assoc]
  rfl

end HarrisCM

end Langlands.Shimura.KottwitzDual
