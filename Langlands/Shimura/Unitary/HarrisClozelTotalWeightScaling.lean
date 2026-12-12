import Langlands.Shimura.Unitary.HarrisClozelFibreWeightAssembly
import Langlands.TraceFormula.DivisionAlgebraProductOrbitalMatching

/-! # Rescaling the unitary test in the weighted fibre identity

The total contributing Gram-class weight `unitaryContributingTotalWeight` is homogeneous in the
test function: multiplying the test by a nonzero constant `c` keeps the contributing Gram classes
and multiplies every Gram-class weight by `c`. With the constant
`fibreWeightConstant D NE NF = 2^r · c · c_E / c_F` of the weighted fibre identity, the identity
`divisionFibreTotalWeight_eq_unitaryContributingTotalWeight_of_places` becomes an equality of the
total weights of `φ` and of `fibreWeightConstant D NE NF · f`, the form in which the comparison
of the twisted trace formula with the unitary trace formula uses it. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open MeasureTheory MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.GroupScheme Langlands.JacquetLanglands Langlands.Shimura.AlgebraInvolution
open scoped TensorProduct NNReal ENNReal CategoryTheory.MonObj CompactlySupported
open Langlands.Shimura.KottwitzLocal Langlands.Algebra Langlands.ClassFieldTheory.Global

namespace Langlands.Shimura.HarrisClozel

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Scaling

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "GQ" => divisionRationalGroup D
local notation "AG" => AdelicGroupPoints F Gd
local notation "AQ" => AdelicGroupPoints ℚ GQ
local notation "Nd" => normOneSubgroup F Gd
local notation "eQ" => divisionRationalAdelicEquiv D

variable (hG₀ : D.rationalUnitaryGroupScheme.IsConnectedReductive)

local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "H₀" => AdelicGroupPoints ℚ G₀
local notation "N₀" => normOneSubgroup ℚ G₀
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀

/-- Contribution to a test is unchanged when the test is multiplied by a nonzero constant. -/
theorem isUnitaryContributing_const_mul_iff {c : ℂ} (hc : c ≠ 0) (f : N₀ → ℂ)
    (u : (Adeles E ⊗[E] A)ˣ) :
    IsUnitaryContributing D (isDivision_of_divisionRing D) hG₀ (fun x => c * f x) u ↔
      IsUnitaryContributing D (isDivision_of_divisionRing D) hG₀ f u := by
  unfold IsUnitaryContributing
  simp only [ne_eq, mul_eq_zero, hc, false_or]

/-- **The constant of the weighted fibre identity.** For local Haar measures `NE`, `NF` on
`G_ℚ` and `G₀` normalized on the good levels outside `S`, the constant `2^r · c · c_E / c_F`,
with `r` the positive centre rank, `c` the Haar scalar of the restriction of scalars and `c_E`,
`c_F` the scalars of `NE`, `NF`. -/
def fibreWeightConstant {S : Finset (Place ℚ)}
    (NE : AdelicHaarFactors ℚ GQ (divisionGoodLevels D) S)
    (NF : AdelicHaarFactors ℚ G₀ (unitaryGoodLevels D) S) : ℂ :=
  (2 : ℂ) ^ divisionPositiveCentreRank F A * (divisionRationalHaarScalar D : ℂ) *
    (NE.scalar : ℂ) / (NF.scalar : ℂ)

theorem fibreWeightConstant_ne_zero {S : Finset (Place ℚ)}
    (NE : AdelicHaarFactors ℚ GQ (divisionGoodLevels D) S)
    (NF : AdelicHaarFactors ℚ G₀ (unitaryGoodLevels D) S) : fibreWeightConstant D NE NF ≠ 0 := by
  have h1 : (divisionRationalHaarScalar D : ℂ) ≠ 0 := by
    exact_mod_cast (divisionRationalHaarScalar_pos D).ne'
  have h2 : (NE.scalar : ℂ) ≠ 0 := by exact_mod_cast NE.scalar_pos.ne'
  have h3 : (NF.scalar : ℂ) ≠ 0 := by exact_mod_cast NF.scalar_pos.ne'
  unfold fibreWeightConstant
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) h1) h2) h3

variable (δ : Aˣ) [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))]

/-- The contributing Gram classes of a nonzero multiple of a test are those of the test. -/
theorem contributingGramClasses_const_mul (ha : D.involution.twistedNorm δ ∈ D.involution.unitary)
    {c : ℂ} (hc : c ≠ 0) (f : N₀ → ℂ) :
    contributingGramClasses D hG₀ δ ha (fun x => c * f x) =
      contributingGramClasses D hG₀ δ ha f := by
  ext q
  simp only [contributingGramClasses, Set.mem_ofPred_eq,
    isUnitaryContributing_const_mul_iff D hG₀ hc]

/-- The adelic orbital integral is linear in the test. -/
theorem unitaryAdelicOrbitalIntegral_const_mul {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀))) [μC.IsMulRightInvariant]
    (c : ℂ) (f : N₀ → ℂ) (x' : N₀) :
    unitaryAdelicOrbitalIntegral D hG₀ δ hp μC (fun x => c * f x) x' =
      c * unitaryAdelicOrbitalIntegral D hG₀ δ hp μC f x' := by
  unfold unitaryAdelicOrbitalIntegral
  split_ifs
  · exact twistedOrbitalIntegral_const_smul _ _ _ c f
  · rw [mul_zero]

/-- The Gram-class weight is linear in the test. -/
theorem unitaryGramClassWeight_const_mul {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀))) [μC.IsMulRightInvariant]
    (c : ℂ) (f : N₀ → ℂ) (q) :
    unitaryGramClassWeight D hG₀ δ hp μC (fun x => c * f x) q =
      c * unitaryGramClassWeight D hG₀ δ hp μC f q := by
  unfold unitaryGramClassWeight
  split_ifs
  · exact unitaryAdelicOrbitalIntegral_const_mul D hG₀ δ hp μC c f _
  · rw [mul_zero]

/-- **Homogeneity of the total contributing weight.** For `c ≠ 0`, the total contributing
Gram-class weight of `c · f` is `c` times that of `f`. -/
theorem unitaryContributingTotalWeight_const_mul {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀))) [μC.IsMulRightInvariant]
    {c : ℂ} (hc : c ≠ 0) (f : N₀ → ℂ) :
    unitaryContributingTotalWeight D hG₀ δ hp μC (fun x => c * f x) =
      c * unitaryContributingTotalWeight D hG₀ δ hp μC f := by
  unfold unitaryContributingTotalWeight
  rw [contributingGramClasses_const_mul D hG₀ δ _ hc, mul_finsum_mem]
  exact finsum_mem_congr rfl fun q _ => unitaryGramClassWeight_const_mul D hG₀ δ hp μC c f q

variable [FiniteDimensional E A] {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

include C in
/-- **The weighted fibre identity with the rescaled unitary test.** Under the hypotheses of
`divisionFibreTotalWeight_eq_unitaryContributingTotalWeight_of_places`, the total class weight of
the canonical norm-one average of `φ` equals the total contributing Gram-class weight of the
canonical norm-one average of `fibreWeightConstant D NE NF · f`. -/
theorem divisionFibreTotalWeight_eq_unitaryContributingTotalWeight_const_mul
    [(haar : Measure AQ).IsMulRightInvariant] [(haar : Measure H₀).IsMulRightInvariant]
    [(haar : Measure N₀).IsMulRightInvariant]
    (hG : IsConnectedReductive Gd) (ha : D.involution.twistedNorm δ ∈ D.involution.unitary)
    {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (μF : Measure (divisionNormOneFibreCentralizer D δ)) [μF.IsHaarMeasure] [μF.Regular]
    [μF.IsMulRightInvariant] (νF : Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ)))
    (hνF : IsCompatible (divisionNormOneFibreCentralizer D δ) (haar : Measure Nd) μF νF)
    (φ : C_c(AG, ℂ)) {S : Finset (Place ℚ)}
    (NE : AdelicHaarFactors ℚ GQ (divisionGoodLevels D) S)
    (NF : AdelicHaarFactors ℚ G₀ (unitaryGoodLevels D) S)
    (hS : ∀ w, (.inl w : Place ℚ) ∈ S)
    (hSgood : ∀ q : Global.FinitePlace ℚ, (.inr q : Place ℚ) ∉ S → IsDivisionGoodPlace D q)
    (φS : ∀ i, PlaceGroupPoints ℚ GQ i → ℂ) (fS : ∀ i, PlaceGroupPoints ℚ G₀ i → ℂ)
    (hlocS : ∀ v ∈ S, ∀ {y₀ : PlaceGroupPoints ℚ GQ v}
      (hy₀ : y₀ ∈ placeTwistedFibre D (D.involution.twistedNorm δ) v)
      (rD : ConjugacyRepresentatives (divisionRationalLocalTwist D v)
        (placeTwistedFibre D (D.involution.twistedNorm δ) v))
      (rU : ConjugacyRepresentatives (MonoidHom.id (PlaceGroupPoints ℚ G₀ v))
        (placeUnitaryStableSet D (D.involution.twistedNorm δ) v))
      (gU : Fin rU.count → PlaceGroupPoints ℚ GQ v)
      (hgU : ∀ l, (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v)
        (rU.rep l : PlaceGroupPoints ℚ G₀ v) =
          (gU l)⁻¹ * divisionRationalLocalPoint D v (D.involution.twistedNorm δ) * gU l),
      IsPlaceStableFibreMatching D ha hreg.out v hy₀ rD rU gU hgU (NE.localMeasure v)
        (NF.localMeasure v) (φS v) (fS v))
    (hφ : IsAdelicFactorization ℚ S φS (divisionGoodLevels D) (φ ∘ (eQ).symm))
    (f : H₀ → ℂ) (hf : IsAdelicFactorization ℚ S fS (unitaryGoodLevels D) f) :
    divisionFibreTotalWeight D δ νF (canonicalNormOneTest F Gd hG φ) =
      unitaryContributingTotalWeight D hG₀ δ hp
        (unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF)
        (canonicalNormOneAverage ℚ G₀ hG₀ fun x => fibreWeightConstant D NE NF * f x) := by
  have h := divisionFibreTotalWeight_eq_unitaryContributingTotalWeight_of_places D hG₀ δ C hG ha
    hp μF νF hνF φ NE NF hS hSgood φS fS hlocS hφ f hf
  have hNF : (NF.scalar : ℂ) ≠ 0 := by exact_mod_cast NF.scalar_pos.ne'
  rw [canonicalNormOneAverage_const_mul,
    unitaryContributingTotalWeight_const_mul D hG₀ δ hp _ (fibreWeightConstant_ne_zero D NE NF)]
  unfold fibreWeightConstant
  field_simp
  linear_combination h

end Scaling

end Langlands.Shimura.HarrisClozel
