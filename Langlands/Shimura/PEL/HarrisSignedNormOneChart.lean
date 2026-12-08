import Langlands.Shimura.PEL.HarrisKottwitzNormOneChart
import Langlands.Shimura.PEL.HarrisKottwitzNormOneHilbertDerivative
import Langlands.Shimura.PEL.HarrisKottwitzNormOneHilbert
import Langlands.Shimura.PEL.HarrisNonEllipticDeformation
import Langlands.Shimura.PEL.HarrisNormOneConstituentCoefficients
import Langlands.Shimura.Unitary.HarrisUnitaryPlaceReindex
import Langlands.Shimura.Unitary.HarrisUnitarySimilitudeConjugation

/-! # The matrix chart on the multiplier-one subgroup of the signed norm-one group

See the paired Markdown.
-/

noncomputable section

open NumberField Algebra
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

universe u v w j

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The multiplier-one subgroups inside the norm-one group and the full similitude group
are continuously isomorphic by forgetting the intermediate subgroup. -/
def normOneUnitaryKernelEquiv {A : Type w} [Ring A] [Algebra ℚ A]
    (σ : AlgebraInvolution ℚ A) : normOneUnitary σ ≃ₜ* (multiplier σ).ker where
  toFun g := ⟨g.val.val, g.property⟩
  invFun g := ⟨⟨g.val, by
    change (multiplier σ g.val) ^ 2 = 1
    rw [show multiplier σ g.val = 1 from g.property, one_pow]⟩, g.property⟩
  left_inv g := Subtype.ext (Subtype.ext rfl)
  right_inv g := Subtype.ext rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {J : Type j} (eI : (E →+* ℝ) ≃ J)

local notation "I" => E →+* ℝ
local notation "σ" => D.rationalInvolution
local notation "σm" => harrisArchimedeanInvolution n I C.distinguished
local notation "G₁" => ↥(normOne σ)
local notation "H" => normOneUnitary σ
local notation "U" => HarrisUnitaryGroup n J (eI C.distinguished)
local notation "HR" => HarrisRealGroup n I C.distinguished
local notation "Kc" => harrisUnitaryCompact n I C.distinguished
local notation "𝔲₀" => (((σ).baseChange ℝ).lieMultiplierHom D.injective_algebraMap_real).ker

/-- The multiplier-one subgroup of the norm-one group is the signature unitary group,
with the places reindexed by `eI`. -/
def harrisNormOneUnitaryChart : H ≃ₜ* U :=
  ((normOneUnitaryKernelEquiv σ).trans (harrisMultiplierOneChart D C)).trans
    (harrisUnitaryPlaceReindex eI)

theorem harrisNormOneUnitaryChart_component (g : H) (i : J) :
    (harrisNormOneUnitaryChart D C eI g).val.val i = pointMatrices D C g.val.val (eI.symm i) := by
  change (harrisUnitaryPlaceReindex eI
    (harrisMultiplierOneChart D C (normOneUnitaryKernelEquiv σ g))).val.val i = _
  rw [harrisUnitaryPlaceReindex_component]
  exact congrArg (fun x : HR => x.val.1.val (eI.symm i))
    (harrisMultiplierOneChart_apply D C (normOneUnitaryKernelEquiv σ g))

private theorem harrisNormOneCompactHom_realChart (k : Kc) :
    harrisRealChartHomeomorph D C (harrisNormOneCompactHom D C k).val =
      (σm).unitaryInclusion k.val := by
  change C.realSimilitudesEquiv D.totallyRealBasis
    ((harrisNormOnePairInclusion D C).groupHom k).val = (σm).unitaryInclusion k.val
  exact congrArg Subtype.val
    ((D.archimedeanCentralizerChartEquiv C).apply_symm_apply
      (harrisUnitaryCompactInclusion n I C.distinguished k))

/-- The compact signature subgroup maps into the multiplier-one subgroup. -/
def harrisNormOneUnitaryCompactHom : Kc →* H :=
  (harrisNormOneCompactHom D C).codRestrict H fun k =>
    (harrisRealChart_multiplier D C (harrisNormOneCompactHom D C k).val).symm.trans
      (congrArg (σm).multiplier (harrisNormOneCompactHom_realChart D C k))

theorem harrisNormOneUnitaryChart_compact (k : Kc) :
    harrisNormOneUnitaryChart D C eI (harrisNormOneUnitaryCompactHom D C k) =
      (harrisUnitaryCompactPlaceReindex eI k).val := by
  apply Subtype.ext
  apply Units.ext
  funext i
  rw [harrisNormOneUnitaryChart_component]
  exact congrArg (fun x : HR => x.val.1.val (eI.symm i))
    (harrisNormOneCompactHom_realChart D C k)

/-- A real direction of zero Lie multiplier exponentiates into the multiplier-one subgroup. -/
def normOneUnitaryPointsExp (X : 𝔲₀) : H :=
  ⟨normOnePointsExp D C X, by
    apply Units.ext
    change Real.exp (((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real X.val) = 1
    rw [show ((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real X.val = 0
      from X.property, Real.exp_zero]⟩

theorem reindexedNormOneLieDirection_mem_realForm (X : 𝔲₀) :
    harrisUnitaryLiePlaceReindex eI (harrisNormOneLieDirection D C X) ∈
      harrisUnitaryRealForm n J (eI C.distinguished) :=
  (harrisUnitaryLiePlaceReindex_mem_realForm_iff eI _).2
    (harrisNormOneLieDirection_mem_realForm D C X)

theorem harrisNormOneUnitaryChart_pointsExp (X : 𝔲₀) (t : ℝ) :
    harrisNormOneUnitaryChart D C eI (normOneUnitaryPointsExp D C (t • X)) =
      harrisUnitaryExpCurve
        (harrisUnitaryLiePlaceReindex eI (harrisNormOneLieDirection D C X))
        (reindexedNormOneLieDirection_mem_realForm D C eI X) t := by
  apply Subtype.ext
  apply Units.ext
  funext i
  rw [harrisNormOneUnitaryChart_component]
  let k := eI.symm i
  let em := D.realMatrixEquiv C
  change em (D.realExp C (t • (X.val : ℝ ⊗[ℚ] A))) k = NormedSpace.exp (t • em X.val k)
  rw [D.realMatrixEquiv_realExp C]
  have he := NormedSpace.map_exp
    (Pi.evalRingHom (fun _ : I => Matrix (Fin n) (Fin n) ℂ) k)
    (continuous_apply k) (em (t • (X.val : ℝ ⊗[ℚ] A)))
  exact he.trans (congrArg NormedSpace.exp (congrFun (em.toLinearMap.map_smul t X.val) k))

end Langlands.Shimura.KottwitzReal

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A 2)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution 2 Φ)
  {J : Type j} (eI : (E →+* ℝ) ≃ J)

local notation "σ" => D.rationalInvolution
local notation "H" => normOneUnitary σ

/-- The choice of an outside element with exchange matrices identifies conjugation in
the norm-one group with exchange conjugation on the signature unitary group. -/
theorem harrisNormOneUnitaryChart_exchange_conj (hplace : ∀ i, i = eI C.distinguished)
    (r : normOne σ) (hr : ∀ i, pointMatrices D C r.val i = harrisExchangeMatrix)
    (g : H) (hg : r * g.val * r⁻¹ ∈ H) :
    harrisNormOneUnitaryChart D C eI ⟨r * g.val * r⁻¹, hg⟩ =
      harrisUnitaryConj (harrisExchangeSimilitude hplace) (harrisNormOneUnitaryChart D C eI g) := by
  apply Subtype.ext
  apply Units.ext
  funext i
  let k := eI.symm i
  have hi : pointMatrices D C r.val⁻¹ k = harrisExchangeMatrix := by
    have h := pointMatrices_inv_mul D C r.val k
    rw [hr] at h
    calc
      pointMatrices D C r.val⁻¹ k =
          pointMatrices D C r.val⁻¹ k * (harrisExchangeMatrix * harrisExchangeMatrix) := by
        rw [harrisExchangeMatrix_mul_self, mul_one]
      _ = harrisExchangeMatrix := by rw [← mul_assoc, h, one_mul]
  rw [harrisNormOneUnitaryChart_component]
  change pointMatrices D C (r.val * g.val.val * r.val⁻¹) k =
    harrisExchangeMatrix * (harrisNormOneUnitaryChart D C eI g).val.val i * harrisExchangeMatrix
  rw [harrisNormOneUnitaryChart_component, pointMatrices_mul_apply, pointMatrices_mul_apply, hr, hi]

end Langlands.Shimura.KottwitzReal
