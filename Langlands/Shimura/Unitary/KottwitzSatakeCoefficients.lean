import Langlands.Shimura.Unitary.KottwitzSphericalBaseChange
import Langlands.Shimura.Unitary.KottwitzHarrisComparison

/-! # Rational coefficients of spherical Satake base change -/

noncomputable section

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open LevelHecke KottwitzUnramified KottwitzDual

theorem grouped_coefficients_apply {ι α F : Type*} [Field F] [CharZero F]
    (f : ι →₀ ℚ) (e : ι → α) (w : α → F) (a : α) :
    (f.sum fun q z => Finsupp.single (e q) ((z : F) * w (e q))) a =
      ((f.mapDomain e a : ℚ) : F) * w a := by
  classical
  rw [Finsupp.sum_apply, Finsupp.mapDomain_apply, Rat.cast_finsupp_sum]
  simp only [Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : e q = a
  · rw [h, Finsupp.single_eq_same, Finsupp.single_eq_same]
  · simp [Finsupp.single_eq_of_ne' h]

theorem sum_weighted_mapDomain {ι α F : Type*} [Field F] [CharZero F]
    (f : ι →₀ ℚ) (e : ι → α) (w : α → F) :
    (f.mapDomain e).sum (fun a z => (z : F) * w a) =
      f.sum fun q z => (z : F) * w (e q) := by
  refine Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => ?_)
  rw [Rat.cast_add, add_mul]

section SatakeBaseChange

open NumberField

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ} {D : TestDatum.{u, v, w, uU} c θ nfun j}

private local instance (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

omit [IsScalarTower E K A] in
theorem SphericalBaseChange.mapDomain_baseExponent_of_satake_eq (B : SphericalBaseChange hΦ D)
    (f : LevelHeckeAlgebra ℚ D.extensionSubgroup) :
    (B.hom f).val.mapDomain B.baseIwasawa.exponent =
      f.val.mapDomain (normCochar n (frobeniusCMPerm hΦ θ) (localDegree p θ nfun * j) ∘
        B.extensionIwasawa.exponent) := by
  classical
  let r := localDegree p θ nfun * j
  let N := normCochar n (frobeniusCMPerm hΦ θ) r
  let z : ℂ := Real.sqrt (p : ℝ)
  let W (a : Cocharacter E n) := z ^ (-twoRhoPairing a)
  let F₁ := (B.hom f).val
  let F₂ := f.val
  change F₁.mapDomain _ = F₂.mapDomain _
  have hz : z ≠ 0 := by
    change (↑(Real.sqrt (p : ℝ)) : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast (Fact.out : p.Prime).pos))
  have hw (a : Cocharacter E n) : z ^ (-((r : ℤ) * twoRhoPairing a)) = W (N a) := by
    change z ^ (-((r : ℤ) * twoRhoPairing a)) =
      z ^ (-twoRhoPairing (normCochar n (frobeniusCMPerm hΦ θ) r a))
    rw [twoRhoPairing_normCochar]
  have h := B.satake_eq f
  change (F₁.sum fun q b =>
      Finsupp.single (B.baseIwasawa.exponent q)
        ((b : ℂ) * z ^ (-(↑(1 : ℕ) : ℤ) * twoRhoPairing (B.baseIwasawa.exponent q)))) =
    (F₂.sum fun q b =>
      Finsupp.single (B.extensionIwasawa.exponent q)
        ((b : ℂ) * z ^ (-(r : ℤ) * twoRhoPairing (B.extensionIwasawa.exponent q)))).mapDomain N at h
  simp only [Finsupp.sum, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single,
    Nat.cast_one, neg_mul, one_mul] at h
  change (F₁.sum fun q z =>
      Finsupp.single (B.baseIwasawa.exponent q) ((z : ℂ) * W (B.baseIwasawa.exponent q))) =
    F₂.sum (fun q b => Finsupp.single (N (B.extensionIwasawa.exponent q))
      ((b : ℂ) * z ^ (-((r : ℤ) * twoRhoPairing (B.extensionIwasawa.exponent q))))) at h
  simp only [hw] at h
  apply Finsupp.ext
  intro a
  have ha := DFunLike.congr_fun h a
  have h₁ := grouped_coefficients_apply F₁ B.baseIwasawa.exponent W a
  have h₂ := grouped_coefficients_apply F₂ (N ∘ B.extensionIwasawa.exponent) W a
  exact_mod_cast mul_right_cancel₀ (zpow_ne_zero _ hz) (h₁.symm.trans (ha.trans h₂))

end SatakeBaseChange

end Langlands.Shimura.KottwitzLocal
