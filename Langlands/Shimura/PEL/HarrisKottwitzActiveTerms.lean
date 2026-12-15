import Langlands.Shimura.PEL.HarrisKottwitzActiveLabels
import Langlands.Shimura.PEL.HarrisKottwitzTripleConjugators

/-! # Linear expansion of the covolume terms on active labels -/
noncomputable section

open MeasureTheory NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.Coefficients Langlands.Shimura.LevelHecke
open Langlands.Shimura.KottwitzDual Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.KottwitzGlobal
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
open scoped BigOperators ENNReal TensorProduct Langlands.Shimura.KottwitzLocal

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.PEL.KottwitzPointCount

set_option backward.isDefEq.respectTransparency.types false
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "σ" => D.rationalInvolution
variable {D} {p : ℕ} [Fact p.Prime]
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {j : ℕ}
  [IsCMField K] {L : Type} [Field L] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L] [Algebra L K] {τ₀ : L →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L K) τ₀)}
  {T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j}

local notation "Gaway" => (σ).PrimeToPoints p

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable {t : KottwitzTriple D p T.extension.field.Carrier} {μaway : Measure Gaway}
  {μp : letI := T.extension.localData.topology
    Measure T.ExtensionPoints}
  (I : RegularTripleOrbitalData T t μaway μp)

namespace RegularTripleOrbitalData

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The crystalline orbital factor that is common to all away labels. -/
def crystalFactor : ℂ :=
  letI := T.extension.localData.topology
  letI := T.extension.localData.valuativeRel
  letI := T.extension.localData.localField
  twistedOrbitalIntegral T.twist t.delta (I.atP.quotient ⟨t.delta, rfl⟩) (complexHeckeFunction T.phi)

theorem hodgeTranslate_of_crystalFactor (h : I.crystalFactor ≠ 0) : HasHodgeTranslate T t.delta := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  by_contra hn
  apply h
  have hz : twistedOrbitFunction T.twist t.delta (complexHeckeFunction T.phi) = 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | _ x =>
      rw [twistedOrbitFunction_mk]
      change orbitLevelTest T.extensionLevel T.representative _ = 0
      by_contra hx
      exact hn ((hasHodgeTranslate_iff T _).mpr
        ⟨x, (orbitLevelTest_ne_zero_iff T.extensionLevel T.representative _).mp hx⟩)
  unfold crystalFactor twistedOrbitalIntegral
  rw [hz, integral_zero']

variable (U : TameLevel D p) (hU : TameLevelSufficientlySmall D p U)
  [μaway.IsHaarMeasure]
local notation "ν" => I.away.quotient ⟨t.away, rfl⟩
local notation "ψ" => twistedOrbitFunction (MonoidHom.id Gaway) t.away

include hU in
/-- With a nonzero crystalline factor, finite supported orbits imply
integrability of the away test on the conjugacy class. -/
theorem integrable_away_of_finite (g : TameGroup D p) [Finite (I.levelOrbits U g)]
    (hδ : I.crystalFactor ≠ 0) :
    letI := T.extension.localData.topology
    μp.IsHaarMeasure → μaway (U.inverseOpposite.subgroup : Set _) = 1 →
    μp (T.extensionSubgroup : Set _) = 1 →
    Integrable (ψ (awayDoubleCosetTest D U g)) ν := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  intro hp ha hm
  by_contra hn
  have hx : ∃ x : Gaway, x⁻¹ * t.away * x ∈
      DoubleCoset.doubleCoset g.unop⁻¹ U.inverseOpposite.subgroup U.inverseOpposite.subgroup := by
    by_contra h
    apply hn
    have hz : ψ (awayDoubleCosetTest D U g) = 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | _ x =>
        rw [twistedOrbitFunction_mk]
        change orbitLevelTest U.inverseOpposite g.unop⁻¹ (x⁻¹ * t.away * x) = 0
        by_contra hx
        obtain ⟨k, l, he⟩ := (orbitLevelTest_ne_zero_iff _ _ _).mp hx
        exact h ⟨x, DoubleCoset.mem_doubleCoset.mpr ⟨k.val, k.property, l.val, l.property, he⟩⟩
    rw [hz]
    exact integrable_zero _ _ _
  obtain ⟨z⟩ := (nonempty_tripleConjugators_iff U g.unop⁻¹ (T := T) (t := t)).mpr
    ⟨hx, I.hodgeTranslate_of_crystalFactor hδ⟩
  have : Nonempty (I.levelOrbits U g) := ⟨I.orbitOf U g z⟩
  have hi : orbitalIntegral t.away ν (awayDoubleCosetTest D U g) = 0 := integral_undef hn
  have he := I.card_levelOrbits U hU g hp ha hm
  rw [hi, mul_zero, zero_mul] at he
  exact Nat.card_pos.ne' (Nat.cast_eq_zero.mp he)

variable {k : Type} [Field k] (s : Finset Gaway) (w : Gaway → k) (ι : k →+* ℂ)
local notation "A₀" => activeLabels U s w ι
local notation "test" => fun g : Gaway => awayDoubleCosetTest D U (MulOpposite.op g⁻¹)
local notation "F" => awayHeckeCombinationTest D U s w ι

include hU in
theorem term_sum_active (χ : (σ).similitudes → ℂ)
    (hfin : ∀ g ∈ A₀, Finite (I.levelOrbits U (MulOpposite.op g.val⁻¹))) :
    letI := T.extension.localData.topology
    μp.IsHaarMeasure → μaway (U.inverseOpposite.subgroup : Set _) = 1 →
    μp (T.extensionSubgroup : Set _) = 1 →
    I.term F χ = ∑ g ∈ A₀, ι (w g.val) * I.term ((test) g.val) χ := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  intro hp ha hm
  by_cases hδ : I.crystalFactor = 0
  · unfold crystalFactor at hδ
    simp only [term, hδ, mul_zero, zero_mul, Finset.sum_const_zero]
  have hint : ∀ g ∈ A₀, Integrable (fun q => ι (w g.val) * ψ ((test) g.val) q) ν := by
    intro g hg
    let := hfin g hg
    exact (I.integrable_away_of_finite U hU (MulOpposite.op g.val⁻¹) hδ hp ha hm).const_mul _
  have he : orbitalIntegral t.away ν F =
      ∑ g ∈ A₀, ι (w g.val) * orbitalIntegral t.away ν ((test) g.val) := by
    have htest : ψ F = fun q => ∑ g ∈ A₀, ι (w g.val) * ψ ((test) g.val) q := by
      funext q
      induction q using Quotient.inductionOn with
      | _ x => exact awayTest_sum_active U s w ι _
    unfold orbitalIntegral twistedOrbitalIntegral
    rw [htest, integral_finsetSum _ hint]
    exact Finset.sum_congr rfl fun g _ => integral_const_mul _ _
  unfold term
  rw [he, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

end RegularTripleOrbitalData
end Langlands.Shimura.PEL.KottwitzPointCount
