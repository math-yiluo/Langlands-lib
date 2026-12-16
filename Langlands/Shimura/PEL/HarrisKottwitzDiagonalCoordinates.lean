import Langlands.Shimura.PEL.HarrisKottwitzMarkingAutomorphism
import Langlands.Shimura.PEL.HarrisKottwitzOrbitFree
import Langlands.Shimura.PEL.HarrisKottwitzRegularAwayCentralizer
import Langlands.Shimura.PEL.HarrisKottwitzRegularNormCentralizer
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerQuotient

/-! # The two components of a rational diagonal point -/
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
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "σ" => D.rationalInvolution
open AlgebraInvolution
open private pointConjugation pointConjugation_tensorScalar from
  Langlands.Shimura.PEL.HarrisKottwitzRegularNormCentralizer
open private ext_awayGeometricTensor awayGeometricCoeff awayGeometricTensor AwayGeometricField from
  Langlands.Shimura.PEL.HarrisKottwitzRegularAwayCentralizer
open private centralizerPoints_diagonal from Langlands.Shimura.PEL.HarrisKottwitzCentralizerQuotient

section Evaluation
variable {R : Type} [CommRing R] [Algebra ℚ R] (γ : (σ).similitudes)
local notation "S" => D.similitudeSubfield γ
local notation "V" => R ⊗[ℚ] A
local notation "a₀" => ((σ).underlyingUnit γ : A)

/-- Two values of one expression in the rational Frobenius over the centre,
obtained by evaluating the generator at the rational entry and at `y`. -/
inductive FrobeniusEvaluation (y : V) : S → V → Prop where
  | generator : FrobeniusEvaluation y ⟨a₀, Algebra.self_mem_adjoin_singleton _ _⟩ y
  | scalar (k : K) : FrobeniusEvaluation y (algebraMap K S k) (1 ⊗ₜ[ℚ] algebraMap K A k)
  | add {u v : S} {x z : V} : FrobeniusEvaluation y u x → FrobeniusEvaluation y v z →
      FrobeniusEvaluation y (u + v) (x + z)
  | mul {u v : S} {x z : V} : FrobeniusEvaluation y u x → FrobeniusEvaluation y v z →
      FrobeniusEvaluation y (u * v) (x * z)

variable {D γ}
omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
theorem FrobeniusEvaluation.exists_value (y : V) (u : S) :
    ∃ z, FrobeniusEvaluation D γ y u z := by
  obtain ⟨u, hu⟩ := u
  change u ∈ Algebra.adjoin K ({a₀} : Set A) at hu
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨_, .generator⟩
  | algebraMap k => exact ⟨_, .scalar k⟩
  | add x z _ _ hx hz =>
    obtain ⟨_, hx⟩ := hx
    obtain ⟨_, hz⟩ := hz
    exact ⟨_, hx.add hz⟩
  | mul x z _ _ hx hz =>
    obtain ⟨_, hx⟩ := hx
    obtain ⟨_, hz⟩ := hz
    exact ⟨_, hx.mul hz⟩

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem FrobeniusEvaluation.geometric {L : Type} [CommRing L] [Algebra ℚ L]
    {y z : V} {u : S} (h : FrobeniusEvaluation D γ y u z)
    (f : R →ₐ[ℚ] L) (g : (σ).Points L)
    (hg : pointConjugation (D := D) g ((1 : L) ⊗ₜ[ℚ] a₀) = changeCoefficients f y) :
    pointConjugation (D := D) g ((1 : L) ⊗ₜ[ℚ] (u : A)) = changeCoefficients f z := by
  induction h with
  | generator => exact hg
  | scalar k =>
    rw [changeCoefficients_tmul, _root_.map_one]
    exact pointConjugation_tensorScalar (D := D) g k
  | add h₁ h₂ ih₁ ih₂ =>
    rw [Subalgebra.coe_add, TensorProduct.tmul_add, _root_.map_add, ih₁, ih₂, _root_.map_add]
  | @mul u v x z h₁ h₂ ih₁ ih₂ =>
    have he : (1 : L) ⊗ₜ[ℚ] (u.val * v.val) = (1 ⊗ₜ[ℚ] u.val) * (1 ⊗ₜ[ℚ] v.val) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [Subalgebra.coe_mul, he, _root_.map_mul, ih₁, ih₂, _root_.map_mul]

end Evaluation
variable {D} {p : ℕ} [Fact p.Prime]
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
  (T : TestDatum.{0, 0, 0, 0} c θ nfun j)

local notation "Gaway" => (σ).PrimeToPoints p
local notation "LocalPoint" => LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable (t : KottwitzTriple D p T.extension.field.Carrier)

local notation "τ" => (σ).similitudeCentralizerInvolution t.rational

variable {T t} {μaway : Measure Gaway}
  {μp : letI := T.extension.localData.topology
    Measure T.ExtensionPoints}
  (I : RegularTripleOrbitalData T t μaway μp)

namespace RegularTripleOrbitalData

/-- A rational point included in the diagonal subgroup of the two local factors. -/
def diagonalPoint (a : (τ).similitudes) : I.diagonal := by
  let := T.extension.localData.topology
  let z := (τ).finiteAdelicDiagonal a
  let y := finiteOrbitEquiv I.awayEquiv I.atPEquiv z
  exact ⟨y.val, y, ⟨z, ⟨a, rfl⟩, rfl⟩, rfl⟩

omit [IsScalarTower E K A] in
theorem diagonalPoint_surjective : Function.Surjective I.diagonalPoint := by
  let := T.extension.localData.topology
  rintro ⟨_, y, ⟨_, ⟨a, rfl⟩, rfl⟩, rfl⟩
  exact ⟨a, rfl⟩

variable (hD : D.IsDivision) (hreg : IsRegularRational D t.rational)
local notation "u" a:max => (VirtualReference.centralizerUnit hD hreg a).val
local notation "Af" => PrimeToFiniteAdeles p
local notation "J" => T.extension.field.Carrier

omit [IsScalarTower E K A] in
theorem diagonalPoint_away (a : (τ).similitudes) :
    FrobeniusEvaluation D t.rational (t.away.val.1 : Af ⊗[ℚ] A) (u a)
      ((I.diagonalPoint a).val.1.val.1 : Af ⊗[ℚ] A) := by
  let := T.extension.localData.topology
  obtain ⟨z, hz⟩ := FrobeniusEvaluation.exists_value (t.away.val.1 : Af ⊗[ℚ] A) (u a)
  suffices z = ((I.diagonalPoint a).val.1.val.1 : Af ⊗[ℚ] A) by rwa [← this]
  apply ext_awayGeometricTensor
  intro v
  obtain ⟨g, hg, ha⟩ := I.awayEquiv_spec v
  have hg' : g * (σ).diagonalPoints _ t.rational * g⁻¹ = (σ).pointsMap (awayGeometricCoeff v) t.away := by
    simpa only [awayGeometricCoeff, AlgebraInvolution.pointsMap_apply_apply,
      DefiniteForms.primeToLocalMap] using hg
  have he := hz.geometric (awayGeometricCoeff v) g
    (congrArg (fun b : (σ).Points (AwayGeometricField v) => b.val.1.val) hg')
  let b := (localSplit p τ ((τ).finiteAdelicDiagonal a)).2
  have hb : DefiniteForms.primeToLocalMap τ p v b = (τ).diagonalPoints _ a := by
    rw [← AlgebraInvolution.finiteLocalMap_diagonal,
      ← DefiniteForms.primeToLocalMap_finiteAdelicPointsSplit τ (Fact.out : p.Prime).ne_zero v]
    rfl
  have hc := ha b
  rw [hb, centralizerPoints_diagonal, (σ).pointsMap_diagonalPoints,
    DefiniteForms.primeToLocalMap, AlgebraInvolution.pointsMap_apply_apply] at hc
  exact he.symm.trans (congrArg (fun d : (σ).Points (AwayGeometricField v) => d.val.1.val) hc.symm)

omit [IsScalarTower E K A] in
theorem diagonalPoint_atP (a : (τ).similitudes) :
    FrobeniusEvaluation D t.rational ((T.norm t.delta).val.1 : J ⊗[ℚ] A) (u a)
      ((I.diagonalPoint a).val.2.val.1 : J ⊗[ℚ] A) := by
  let := T.extension.localData.topology
  obtain ⟨z, hz⟩ := FrobeniusEvaluation.exists_value ((T.norm t.delta).val.1 : J ⊗[ℚ] A) (u a)
  suffices z = ((I.diagonalPoint a).val.2.val.1 : J ⊗[ℚ] A) by rwa [← this]
  let e := T.extension.embedding.restrictScalars ℚ
  apply AlgebraInvolution.changeCoefficients_injective (f := e) e.injective
  obtain ⟨g, hg, ha⟩ := I.atPEquiv_spec
  rw [baseGeometricPoints, (σ).pointsMap_diagonalPoints] at hg
  have he := hz.geometric e g
    (congrArg (fun b : (σ).Points (PadicAlgCl p) => b.val.1.val) hg)
  let b := (localSplit p τ ((τ).finiteAdelicDiagonal a)).1
  have hb : b = (τ).diagonalPoints (BaseField p) a := by
    unfold b
    rw [localSplit_apply_fst, AlgebraInvolution.finiteLocalMap_diagonal]
  have hc := ha b
  rw [hb, centralizerPoints_diagonal, baseGeometricPoints, (σ).pointsMap_diagonalPoints] at hc
  exact he.symm.trans (congrArg (fun d : (σ).Points (PadicAlgCl p) => d.val.1.val) hc.symm)

end RegularTripleOrbitalData
end Langlands.Shimura.PEL.KottwitzPointCount
