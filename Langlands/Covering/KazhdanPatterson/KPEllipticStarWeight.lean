import Langlands.Covering.KazhdanPatterson.KPEllipticStarNonvanishing
import Langlands.Covering.KazhdanPatterson.KPHeckeOrbitalDescent
import Langlands.Covering.KazhdanPatterson.KPKazhdanDensityStatement
import Langlands.BaseChange.WeylTorusNormImage

/-! # The elliptic Weyl weight of a normalized star comparison -/

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands HarmonicAnalysis
open Classification (HasScalarCharacter)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

private theorem weight_square (x y w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (n : ℕ) (C : ℝ) (hC : 0 < C) (A B d : ℂ) (hd : d ≠ 0)
    (he : (Real.sqrt y : ℂ) * d * A = d * (C : ℂ)⁻¹ * (n * ((Real.sqrt x : ℂ) * B))) :
    ((y / w : ℝ) : ℂ) * (‖A‖ : ℂ) ^ 2 =
      ((((n : ℝ) / C) ^ 2 : ℝ) : ℂ) * (((x / w : ℝ) : ℂ) * (‖B‖ : ℂ) ^ 2) := by
  have h : (Real.sqrt y : ℂ) * A = ((n : ℂ) / C) * ((Real.sqrt x : ℂ) * B) := by
    apply mul_left_cancel₀ hd
    rw [← mul_assoc, mul_comm d, he, div_eq_mul_inv]
    ring
  have hh := congrArg (fun z : ℂ => ‖z‖ ^ 2) h
  simp only [norm_mul, norm_div, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hC, mul_pow, Real.sq_sqrt hx,
    Real.sq_sqrt hy] at hh
  apply_fun Complex.ofReal at hh
  push_cast at hh ⊢
  simp only [div_eq_mul_inv] at hh ⊢
  linear_combination (w : ℂ)⁻¹ * hh

open private kp_elliptic_finsum from Langlands.Covering.KazhdanPatterson.KPEllipticPowerFibre

universe u

/-- At a regular elliptic power the normalized star comparison gives the
square of the elliptic multiplier, including the rational Weyl denominator. -/
def KPEllipticStarWeightStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ} [NeZero n], 0 < r → ∀ (hn : (n : F) ≠ 0)
    (hζ : (primitiveRoots n F).Nonempty) (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    (∀ t u : Fin r → Fˣ, (κ.pointwiseMul (determinantTwist H c))
      (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ω : Fˣ →* ℂˣ),
    (∀ z : rootsOfUnity n F, ω z.val = 1) →
    ∀ {W : Type u} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W)
      (hπ : IsAdmissible π), HasScalarCharacter π GeneralLinear.scalar ω →
    letI := LocalFieldTopology.generalLinear_t2Space F r
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    ∀ (T : WeylTorus F r) (x : T.val), IsRegularElliptic (x.val ^ n) →
    ∀ (A : ℂ) (b : GeneralLinear r F → ℂ),
    (∀ t, t ^ n = x.val ^ n → HasCharacterValue π hπ t (b t)) →
    (kpWeylDiscriminantFactor (x.val ^ n) : ℂ) *
      (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r * A =
      ((LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r *
        ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ)) *
        ∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = x.val ^ n),
          (kpWeylDiscriminantFactor t : ℂ) * b t * (ε.val (kpTwistedStarLiftRatio hn κ H c x.val t) : ℂ) →
    IsGoodCoverElement (projection (κ.pointwiseMul (determinantTwist H c)))
      (kpTwistedStarMap hn κ H c x.val) ∧
    (T.integrationWeight (x ^ n) : ℂ) * (‖A‖ : ℂ) ^ 2 =
      ((((n : ℝ) / kpCharacterLiftConstant F r n c) ^ 2 : ℝ) : ℂ) *
        ((T.integrationWeight x : ℂ) * (‖b x.val‖ : ℂ) ^ 2)

theorem kpEllipticStarWeight : KPEllipticStarWeightStatement.{u} := by
  intro F _ _ _ _ _ r n _ hr hn hζ κ H c hH hτ ε ω hω W _ _ π hπ hact
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  intro T x hx A b hb he
  constructor
  · intro y hy
    apply commute_kpTwistedStarMap_of_commute_projection
    rw [projection_kpTwistedStarMap] at hy
    have hm : projection (κ.pointwiseMul (determinantTwist H c)) y ∈ glCentralizer (x ^ n : T.val).val := by
      rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
      exact hy
    rw [T.glCentralizer_eq (γ := x ^ n) hx.1] at hm
    exact T.val_commute ⟨_, hm⟩ x
  have hratio (t : GeneralLinear r F) (ht : t ^ n = x.val ^ n) :
      kpTwistedStarLiftRatio hn κ H c x.val t = 1 := by
    obtain ⟨z, rfl⟩ := (kp_elliptic_pow_eq_iff hζ hx t).mp ht
    rw [kpTwistedStarLiftRatio, kpStar_scalar_root hζ hn (fun z => Subtype.ext z.property)
      κ H c hH hτ x.val hx.1 z, mul_inv_cancel]
    rfl
  rw [kp_elliptic_finsum hζ hr hx _] at he
  · rw [hratio _ rfl, map_one, Units.val_one, mul_one] at he
    exact weight_square _ _ _ (AbsoluteValue.nonneg _ _) (AbsoluteValue.nonneg _ _)
      n _ (kpCharacterLiftConstant_pos F r n c) A (b x.val) _
      (pow_ne_zero r (Complex.ofReal_ne_zero.mpr (AbsoluteValue.pos _ hn).ne')) he
  · intro z
    have hz := hasCharacterValue_mul_left_of_scalar (hb _ rfl) (hact z.val)
    rw [hω z, Units.val_one, one_mul] at hz
    have ht := (kp_elliptic_pow_eq_iff hζ hx _).mpr ⟨z, rfl⟩
    rw [hratio _ ht, hratio _ rfl, (hb _ ht).unique hz]
    simp only [kpWeylDiscriminantFactor, weylDiscriminant_scalar_mul]

end Langlands.KazhdanPatterson
