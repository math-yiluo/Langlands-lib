import Langlands.Shimura.Satake.IwasawaSatake
import Langlands.Shimura.Unitary.KottwitzSatakeConvolution

/-! # The unnormalized Iwasawa valuation of a unitary chart -/

noncomputable section

open scoped Classical

set_option autoImplicit false

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open NumberField KottwitzUnramified KottwitzDual LevelHecke SatakeAlgebra

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {S : Type uS} [Field S] [Algebra ℚ S]
variable {C : GeometricChart c θ} {e : S →ₐ[ℚ] PadicAlgCl p}

local notation "G" => σ.rationalInvolution.Points S

variable {J : Subgroup (σ.rationalInvolution.Points S)}
variable (I : IwasawaExponents (σ := σ) (c := c) (θ := θ) (S := S) hΦ C e J)

/-- The points whose left translation adds a constant to the Iwasawa exponent. -/
def IwasawaExponents.exponentTranslations : Subgroup G where
  carrier := {g | ∀ q : G ⧸ J,
    I.exponent (g • q) = I.exponent (g : G ⧸ J) + I.exponent q}
  one_mem' := fun q => by rw [one_smul, I.exponent_one, zero_add]
  mul_mem' {g h} hg hh := by
    change (∀ q : G ⧸ J, I.exponent (g • q) = _) at hg
    change (∀ q : G ⧸ J, I.exponent (h • q) = _) at hh
    intro q
    rw [mul_smul, hg, hh, ← add_assoc, ← hg,
      MulAction.Quotient.smul_mk, smul_eq_mul]
  inv_mem' {g} hg := by
    change (∀ q : G ⧸ J, I.exponent (g • q) = _) at hg
    have hinv (q : G ⧸ J) : I.exponent (g⁻¹ • q) =
        -I.exponent (g : G ⧸ J) + I.exponent q := by
      have h := hg (g⁻¹ • q)
      rw [smul_inv_smul g q] at h
      rw [h, neg_add_cancel_left]
    have h := hinv ((1 : G) : G ⧸ J)
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, I.exponent_one, add_zero] at h
    exact fun q => (hinv q).trans (congrArg (· + I.exponent q) h.symm)

/-- A chart exponent is an Iwasawa valuation with respect to the level and the
subgroup of exponent translations. -/
def IwasawaExponents.iwasawaValuation : IwasawaValuation J I.exponentTranslations
    (Cocharacter E n) where
  toFun g := I.exponent (g : G ⧸ J)
  map_mul_mem g k hk := by rw [QuotientGroup.mk_mul_of_mem g hk]
  map_mem_mul b g hb := by
    change (∀ q : G ⧸ J, I.exponent (b • q) = _) at hb
    simpa only [MulAction.Quotient.smul_mk, smul_eq_mul] using hb (g : G ⧸ J)
  exists_mul_eq g := by
    obtain ⟨t, u, ht, hu, hg⟩ := (I.exponent_spec (g : G ⧸ J) _).mp rfl
    refine ⟨t * u, ?_, (t * u)⁻¹ * g, QuotientGroup.eq.mp hg.symm, by group⟩
    intro q
    change I.exponent ((t * u) • q) = I.exponent ((t * u : G) : G ⧸ J) + I.exponent q
    rw [← hg, I.exponent_smul ht hu]

@[simp]
theorem IwasawaExponents.iwasawaValuation_coset (q : G ⧸ J) :
    I.iwasawaValuation.coset q = I.exponent q := by
  induction q using QuotientGroup.induction_on with
  | H g => rfl

/-- The unnormalized coefficients sum the rational values in each exponent fibre. -/
theorem IwasawaExponents.iwasawaValuation_satake_coeff (f : LevelHeckeAlgebra ℚ J)
    (a : Cocharacter E n) :
    (I.iwasawaValuation.satake ℚ f).coeff a =
      (heckeFun f).mapDomain I.exponent a := by
  rw [IwasawaValuation.satake_coeff, Finsupp.mapDomain_apply]
  exact Finsupp.sum_congr fun q _ => by simp [Finsupp.single_apply]

end Langlands.Shimura.KottwitzLocal
