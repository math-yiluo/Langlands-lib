import Langlands.Representation.RealReductive.Bridge.HarrisOrbitalMeasures
import Langlands.Shimura.PEL.HarrisKottwitzClosedOrbits
import Langlands.Shimura.PEL.HarrisKottwitzOrbitalIntegrability
import Langlands.Shimura.PEL.HarrisNormOneCoefficientEllipticConvergenceProof
import Langlands.Shimura.PEL.HarrisNormOneCoefficientNonEllipticVanishingProof
import Langlands.Shimura.PEL.HarrisNormOneEllipticCharacter

/-!
# Linearity of the regular orbital integrals of a coefficient plus tests

At a regular semisimple Harris point the orbit functions of the normalized inverse
coefficient of a discrete series and of every Harris test are integrable on the
centralizer quotient. Hence the orbital integral on `⁰G` of a finite combination
`∑ a_f f + t b` is the same combination of the normalized Harris orbital integrals.
-/

noncomputable section

open scoped InnerProductSpace
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura Langlands.Shimura.KottwitzReal MeasureTheory

namespace Langlands.RealReductive.Bridge

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

set_option quotPrecheck false

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- The inverse of the normalized point of a regular elliptic element is regular semisimple
and elliptic. -/
theorem isRegularSemisimple_isElliptic_normalized_inv {γ : G}
    (hγ : KottwitzReal.IsRegularSemisimple D C γ) (he : KottwitzReal.IsElliptic D C γ) :
    KottwitzReal.IsRegularSemisimple D C ((normalized σ γ)⁻¹ : G₁).val ∧
      KottwitzReal.IsElliptic D C ((normalized σ γ)⁻¹ : G₁).val := by
  let g := (normalized σ γ).val
  have hpos : 0 < (multiplier σ γ : ℝ) := by
    let T := pointMatrices D C γ C.distinguished
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root T.charpoly (by
      rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
      exact_mod_cast (Nat.zero_lt_of_lt D.rank_gt_one).ne')
    have hroot := (Polynomial.mem_roots T.charpoly_monic.ne_zero).mpr hz
    have hn := he C.distinguished z hroot
    exact lt_of_le_of_ne (hn ▸ Complex.normSq_nonneg z) (multiplier σ γ).ne_zero.symm
  have hν : (multiplier σ g : ℝ) = 1 := by
    change (multiplier σ ((scalarPoint σ (scale σ γ))⁻¹ * γ) : ℝ) = 1
    rw [map_mul, map_inv, multiplier_scalarPoint, Units.val_mul, Units.val_inv_eq_inv_val]
    change ((Real.sqrt |(multiplier σ γ : ℝ)|) ^ 2)⁻¹ * (multiplier σ γ : ℝ) = 1
    rw [Real.sq_sqrt (abs_nonneg _), abs_of_pos hpos, inv_mul_cancel₀ (multiplier σ γ).ne_zero]
  have hroots (τ : E →+* ℝ) :
      (pointMatrices D C g⁻¹ τ).charpoly.roots =
        (pointMatrices D C g τ).charpoly.roots.map (fun z => z⁻¹) := by
    let U := pointMatrixUnitAt D C g τ
    have hU : (U : Matrix (Fin n) (Fin n) ℂ) = pointMatrices D C g τ :=
      pointMatrixUnitAt_val D C g τ
    have hi : pointMatrices D C g⁻¹ τ = (pointMatrices D C g τ)⁻¹ := by
      rw [← hU, ← Matrix.coe_units_inv]
      calc
        pointMatrices D C g⁻¹ τ =
            pointMatrices D C g⁻¹ τ * (U.val * U⁻¹.val) := by simp
        _ = U⁻¹.val := by rw [← mul_assoc, hU, pointMatrices_inv_mul D C, one_mul]
    rw [hi]
    exact Langlands.BaseChange.roots_charpoly_inv_of_splits _ (hU ▸ U.isUnit)
      (IsAlgClosed.splits _)
  change KottwitzReal.IsRegularSemisimple D C g⁻¹ ∧ KottwitzReal.IsElliptic D C g⁻¹
  constructor
  · intro τ
    rw [hroots, Multiset.nodup_map_iff_of_injective inv_injective]
    let z : ℂ := ↑((scale σ γ : ℝ)⁻¹)
    have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (scale σ γ).ne_zero)
    change (pointMatrices D C (normalized σ γ).val τ).charpoly.roots.Nodup
    rw [pointMatrices_normalized, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    change (z • pointMatrices D C γ τ).charpoly.roots.Nodup
    rw [Langlands.BaseChange.AuxiliaryTransfer.charpoly_smul_eq_scaleRoots hz,
      Polynomial.roots_scaleRoots _ hz.isUnit, Multiset.nodup_map_iff_of_injective
        (mul_right_injective₀ hz)]
    exact hγ τ
  · intro τ z hz
    rw [hroots] at hz
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hz
    rw [Complex.normSq_inv, map_inv, Units.val_inv_eq_inv_val, hν,
      normSq_root_normalized_of_isElliptic D C he hq]

/-- The orbit function of a scalar multiple is the scalar multiple of the orbit function. -/
theorem twistedOrbitFunction_id_const_smul {H : Type*} [Group H] (δ : H) (s : ℂ)
    (f : H → ℂ) :
    twistedOrbitFunction (MonoidHom.id H) δ (s • f) =
      s • twistedOrbitFunction (MonoidHom.id H) δ f := by
  funext q
  induction q using Quotient.inductionOn with
  | h y => rfl

variable [Module.Finite ℚ A]

/-- On a semisimple normalized orbit, the orbit function of the restriction of a Harris test
to the norm-one group is integrable for every compatible quotient measure. -/
theorem integrable_twistedOrbitFunction_harrisTest
    {χ : Subgroup.center G →* ℂˣ} (f : KottwitzReal.TestFunction σ χ)
    {μ : MeasureTheory.Measure G₁} {c : ℝ} {γ : G} (hγ : KottwitzReal.IsSemisimple D C γ)
    (O : OrbitalMeasures D C μ γ c) :
    Integrable (twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ)
      (fun g : G₁ => f.toFun g.val)) O.quotient := by
  have hI := integrable_orbitalTest_of_isSemisimple D C f γ hγ O
  rw [orbitalTest_eq_scale_smul D f γ, twistedOrbitFunction_id_const_smul] at hI
  exact (integrable_smul_iff (Units.ne_zero _) _).mp hI

/-- At a regular semisimple point, the orbit function of the normalized inverse coefficient
of a discrete series with central character `χ⁻¹` is integrable for every compatible quotient
measure: off the elliptic set by the non-elliptic vanishing theorem, and on it by the
elliptic convergence theorem and the comparison of the group and quotient integrals. -/
theorem integrable_twistedOrbitFunction_harrisCoefficient
    {χ : Subgroup.center G →* ℂˣ} {μ : MeasureTheory.Measure G₁} (hμ : μ.IsHaarMeasure)
    {P₀ : RealRepresentation.{u,v,w,h} D C} {x : P₀.finitePart.toSubmodule} {d : ℝ}
    (hds : P₀.IsDiscreteSeries μ) (hχ : KottwitzReal.HasCentralCharacter σ P₀.linearAction χ⁻¹)
    (hx : P₀.IsNormalizedInverseCoefficient μ x d)
    {γ : G} (hγ : KottwitzReal.IsRegularSemisimple D C γ) {c : ℝ}
    (O : OrbitalMeasures D C μ γ c) :
    Integrable (twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ)
      (fun g : G₁ => (d : ℂ) * ⟪(x : P₀.Space), P₀.action g.val⁻¹ (x : P₀.Space)⟫_ℂ))
      O.quotient := by
  let b : G₁ → ℂ := fun g => (d : ℂ) * ⟪(x : P₀.Space), P₀.action g.val⁻¹ (x : P₀.Space)⟫_ℂ
  by_cases he : KottwitzReal.IsElliptic D C γ
  · have hb : Continuous b :=
      continuous_const.mul (continuous_const.inner
        (P₀.continuous_action.comp ((continuous_subtype_val.inv).prodMk continuous_const)))
    have hV := isRegularSemisimple_isElliptic_normalized_inv D C hγ he
    have hconv := (harrisNormOneCoefficientEllipticConvergence D C χ μ hμ P₀ x d hds hχ hx).1
      (normalized σ γ)⁻¹ hV
    simp only [inv_inv] at hconv
    exact (harrisRegularEllipticConjugacyAverage D C μ hμ γ hγ he c O b hb).1.mp hconv
  · exact (harrisNormOneCoefficientNonEllipticVanishing D C χ μ hμ P₀ x d hds hχ hx γ hγ he
      c O).1

/-- The orbital integral on `⁰G` of `∑ a_f f + t b`, for the pushed-forward Harris measures,
is the combination `t O(b) + ∑ a_f O(f)` of the normalized Harris orbital integrals of the
normalized inverse coefficient `b` and of the restricted tests `f`. -/
theorem orbitalIntegralOn_harrisCoefficient_add_tests
    {χ : Subgroup.center G →* ℂˣ} {μ : MeasureTheory.Measure G₁} (hμ : μ.IsHaarMeasure)
    {P₀ : RealRepresentation.{u,v,w,h} D C} {x : P₀.finitePart.toSubmodule} {d : ℝ}
    (hds : P₀.IsDiscreteSeries μ) (hχ : KottwitzReal.HasCentralCharacter σ P₀.linearAction χ⁻¹)
    (hx : P₀.IsNormalizedInverseCoefficient μ x d) (t : ℂ)
    (a : {f : KottwitzReal.TestFunction σ χ // KottwitzReal.IsCentrallyCovariant D f} →₀ ℂ)
    {γ : G} (hγ : KottwitzReal.IsRegularSemisimple D C γ) {c : ℝ}
    (O : OrbitalMeasures D C μ γ c) :
    orbitalIntegralOn (harrisOrbitalMeasureData D C O)
        (fun g => (a.sum fun f s => s * f.val.toFun (g : G)) +
          t * ((d : ℂ) * ⟪(x : P₀.Space), P₀.action (g : G)⁻¹ (x : P₀.Space)⟫_ℂ)) =
      t * orbitalIntegral (normalized σ γ) O.quotient
          (fun g : G₁ => (d : ℂ) * ⟪(x : P₀.Space), P₀.action g.val⁻¹ (x : P₀.Space)⟫_ℂ) +
        a.sum (fun f s => s * orbitalIntegral (normalized σ γ) O.quotient
          (fun g : G₁ => f.val.toFun g.val)) := by
  let b : G₁ → ℂ := fun g => (d : ℂ) * ⟪(x : P₀.Space), P₀.action g.val⁻¹ (x : P₀.Space)⟫_ℂ
  let T : {f : KottwitzReal.TestFunction σ χ // KottwitzReal.IsCentrallyCovariant D f} →
      LeftQuotient (twistedCentralizer (MonoidHom.id G₁) (normalized σ γ)) → ℂ :=
    fun f => twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ)
      (fun g : G₁ => f.val.toFun g.val)
  let B := twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ) b
  have hT (f : {f : KottwitzReal.TestFunction σ χ // KottwitzReal.IsCentrallyCovariant D f}) :
      Integrable (T f) O.quotient :=
    integrable_twistedOrbitFunction_harrisTest D C f.val (hγ.isSemisimple D C) O
  have hB : Integrable B O.quotient :=
    integrable_twistedOrbitFunction_harrisCoefficient D C hμ hds hχ hx hγ O
  refine (orbitalIntegralOn_harrisOrbitalMeasureData D C O
    (fun g : G => (a.sum fun f s => s * f.val.toFun g) +
      t * ((d : ℂ) * ⟪(x : P₀.Space), P₀.action g⁻¹ (x : P₀.Space)⟫_ℂ))).trans ?_
  have hOF : twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ)
      (fun g : G₁ => (a.sum fun f s => s * f.val.toFun g.val) +
        t * ((d : ℂ) * ⟪(x : P₀.Space), P₀.action g.val⁻¹ (x : P₀.Space)⟫_ℂ)) =
      fun q => (∑ f ∈ a.support, a f * T f q) + t * B q := by
    funext q
    induction q using Quotient.inductionOn with
    | h y => rfl
  change (∫ q, twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ) _ q ∂O.quotient) = _
  rw [hOF, integral_add (integrable_finsetSum _ fun f _ => (hT f).const_mul (a f))
    (hB.const_mul t), integral_finsetSum _ fun f _ => (hT f).const_mul (a f),
    integral_const_mul, add_comm]
  simp only [integral_const_mul]
  rfl

end Langlands.RealReductive.Bridge
