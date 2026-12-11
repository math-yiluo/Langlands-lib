import Langlands.Covering.KazhdanPatterson.KPRankOneCocycle
import Langlands.Covering.KazhdanPatterson.KPExceptionalImageKernels

/-! # The finite simple inverse for the scalar quotient -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear (permutation)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open MeasureTheory

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ϖ : Fˣ} {hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ}
  {hn : (n : F) ≠ 0}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v}
  {μF : @Measure F (borel F)}
  (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
  (hex : KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μF)

set_option hygiene false

local notation "twist" X:arg z:arg =>
  KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z
local notation "den" X:arg w:arg z:arg =>
  kpIntertwiningNormalizingDenominator ϖ w (kpUnramifiedRootCharacters hϖ X H c hA hσ z)
local notation "scalar" X:arg hg:arg z:arg =>
  kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X hg z
local notation "mass" => (μF (FML.ringOfIntegers F : Set F)).toReal

/-- The canonical scalar continuation divided by its shifted Tate denominator. -/
def kpCanonicalScalarQuotient (X : KPPrincipalSeriesCharacter σ D ε)
    {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    (hg : projection σ g = permutation (s + 1) F w) (z : Fin (s + 1) → ℂˣ)
    (φ : σ.Extension → ℂ) : σ.Extension → ℂ :=
  (den X w z)⁻¹ • (scalar X hg z) φ

variable (X : KPPrincipalSeriesCharacter σ D ε) (i : Fin s) {g : σ.Extension}
  (hg : projection σ g = permutation (s + 1) F (simpleSwap i))
  (hg' : projection σ g⁻¹ = permutation (s + 1) F (simpleSwap i))

local notation "w" => simpleSwap i
local notation "Q" => X.weylTwist hg
local notation "transport" z:arg => (fun j => z ((simpleSwap i).symm j))
local notation "scale" => kpIntertwiningNormalizationScale hn X H c hA hσ mass (simpleSwap i)
local notation "quotient" X:arg hg:arg z:arg => kpCanonicalScalarQuotient hμF hex X hg z

/-- For inverse lifts of a simple reflection, the two scalar quotients compose to
the inverse square of the conductor and Haar normalization scale. -/
def KPFiniteCanonicalSimpleInverseStatement : Prop :=
  letI := D.topology
  ∀ (z : Fin (s + 1) → ℂˣ) (u : ((twist X z).principalSeries hn).obj),
    (den X (w) z) ≠ 0 → (den (Q) (w) (transport z)) ≠ 0 →
    ∃ v : ((twist (Q) (transport z)).principalSeries hn).obj,
      (twist (Q) (transport z)).scalarValue hn v =
        (quotient X hg z) ((twist X z).scalarValue hn u) ∧
      (quotient (Q) hg' (transport z)) ((twist (Q) (transport z)).scalarValue hn v) =
        (scale ^ 2)⁻¹ • (twist X z).scalarValue hn u

set_option maxHeartbeats 1200000 in
theorem kpFiniteCanonicalSimpleInverse {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ b : Fˣ, b ^ n = a) :
    KPFiniteCanonicalSimpleInverseStatement hμF hex X i hg hg' := by
  let := D.topology
  intro z u hd hd'
  have hid : projection σ (g⁻¹ * g) = permutation (s + 1) F 1 := by simp
  have hprod : projection σ (g⁻¹ * g) = permutation (s + 1) F (w * w) := by
    rw [simpleSwap_mul_self]
    exact hid
  have hscale := kpIntertwiningNormalizationScale_weylTwist_simpleReflection hn H c hA hσ
    (show i.castSucc.val + 1 = i.succ.val by simp) X mass hg
  change kpIntertwiningNormalizationScale hn (Q) H c hA hσ mass w = scale at hscale
  have hc := kpCanonicalCocycleAt_simpleSwap hμF hex hζ hskew hrad X i hg' hg hprod z u
  rw [kpCanonicalScalarFamily_congr (hμF := hμF) hex hprod hid rfl rfl (simpleSwap_mul_self i) z,
    kpCanonicalScalarFamily_one (hμF := hμF) hex X hid z u,
    simpleSwap_mul_self, kpIntertwiningNormalizingDenominator_one,
    kpIntertwiningNormalizationScale_one, hscale] at hc
  have hclear :
      ((den (Q) (w) (transport z)) * (den X (w) z)) • (twist X z).scalarValue hn u =
        (scale * scale) • (scalar (Q) hg' (transport z))
          ((scalar X hg z) ((twist X z).scalarValue hn u)) := by
    simpa only [inv_mul_cancel, NormalizedTwoCocycle.Extension.one_left, map_one, Units.val_one, inv_one,
      one_smul, one_mul, mul_one] using hc
  have ha := kpIntertwiningNormalizationScale_ne_zero hn H c hA hσ X
    (measure_ringOfIntegers_toReal_ne_zero μF hμF) w
  obtain ⟨v, hv⟩ := kpCanonicalScalarFamily_mem_range (hμF := hμF) hex X hg z u
  have hv' : (twist (Q) (transport z)).scalarValue hn ((den X (w) z)⁻¹ • v) =
      (quotient X hg z) ((twist X z).scalarValue hn u) :=
    congrArg (fun φ : σ.Extension → ℂ => (den X (w) z)⁻¹ • φ) hv
  refine ⟨(den X (w) z)⁻¹ • v, hv', ?_⟩
  rw [hv']
  unfold kpCanonicalScalarQuotient
  rw [← hv, kpCanonicalScalarFamily_smul, hv, smul_smul]
  have hcomp := congrArg (fun φ : σ.Extension → ℂ => (scale * scale)⁻¹ • φ) hclear
  simp only [smul_smul, inv_mul_cancel₀ (mul_ne_zero ha ha), one_smul] at hcomp
  rw [← hcomp, smul_smul]
  congr 1
  rw [pow_two]
  field_simp [hd, hd']

end Langlands.KazhdanPatterson
