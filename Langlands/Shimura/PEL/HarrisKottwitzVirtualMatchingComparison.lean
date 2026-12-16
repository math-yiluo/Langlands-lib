import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMNormComparison
import Langlands.Galois.CoefficientIdentification

/-! # A complex comparison preserving the section orders -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open scoped TensorProduct
open KottwitzLocal
open KottwitzDual KottwitzUnramified VirtualWitt VirtualDatum
open Langlands.CentralSimple
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
set_option maxRecDepth 5000

section Comparison
variable {L : Type} [Field L] [NumberField L] {p : ℕ} [Fact p.Prime]
    (θ : ℂ →+* PadicAlgCl p) (τ : L →+* ℂ)

/-- A field isomorphism agreeing with the specified embedding on `τ(L)`. -/
def matchingComparison : ℂ ≃+* PadicAlgCl p :=
  (exists_padicAlgClComplexEquiv_extending p (θ.comp τ) τ).choose.symm

theorem matchingComparison_apply (x : L) : matchingComparison θ τ (τ x) = θ (τ x) := by
  let e := (exists_padicAlgClComplexEquiv_extending p (θ.comp τ) τ).choose
  have h : e (θ (τ x)) = τ x := (exists_padicAlgClComplexEquiv_extending p (θ.comp τ) τ).choose_spec x
  exact (congrArg e.symm h.symm).trans (e.symm_apply_apply _)

private theorem fixed_iff (η : ℂ →+* PadicAlgCl p) :
    frobeniusPerm L p η τ = τ ↔ ∀ x, geometricFrobenius p (η (τ x)) = η (τ x) := by
  simp only [← theta_frobeniusPerm_apply]
  exact ⟨fun h x => congrArg η (DFunLike.congr_fun h x),
    fun h => RingHom.ext fun x => η.injective (h x)⟩

theorem matchingComparison_fixed :
    frobeniusPerm L p (matchingComparison θ τ).toRingHom τ = τ ↔ frobeniusPerm L p θ τ = τ := by
  rw [fixed_iff, fixed_iff]
  simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, matchingComparison_apply]

end Comparison
variable
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    [Module.Finite ℚ A]
private local instance (R : PadicField.{0} p) : CharZero R.Carrier :=
  Algebra.charZero_of_charZero (Padic p) R.Carrier
variable (U : FrobeniusExtension.{0} p r) (t : KottwitzTriple D p U.field.Carrier)
    (hm : t.HasMatchingNorm (U.frobenius.restrictScalars ℚ) r (U.embedding.restrictScalars ℚ))
variable {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p} {B : GeometricChart c θ}
local notation "θ'" => matchingComparison θ τ₀
local notation "S" => D.similitudeSubfield t.rational
local notation "J" => U.field.Carrier

namespace WittQuadratic
variable {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {Wc : WittClosure p k} (Q : WittQuadratic Wc (matchingComparison θ τ₀).toRingHom τ₀)
    (i : PeriodicEmbedding p k U.frobenius r)
local notation "F" => FractionRing (WittVector p k)

omit [IsCMField L] [PerfectRing k p] in
private theorem embedding_eq (Q₀ : WittQuadratic Wc θ τ₀) : Q.embedding = Q₀.embedding := by
  ext x
  apply (algebraMap F (AlgebraicClosure F)).injective
  rw [Q.embedding_spec, Q₀.embedding_spec]
  exact congrArg Wc.map (matchingComparison_apply θ τ₀ x)

/-- The order conditions depend only on the comparison on the selected
quadratic field. The cocharacter hypothesis can keep its original chart. -/
theorem returnedParity_matching (hD : D.IsDivision) (hreg : IsRegularRational D t.rational)
    (hi : ∀ x, Wc.map (U.embedding x) = algebraMap F (AlgebraicClosure F) (i.embedding x))
    (hu : IsUnramifiedAt (rationalPrimePlace p) L)
    {nfun : (K →+* ℂ) → ℕ} (h : HasVirtualCocharacter U B nfun t.delta)
    (he : Even (Module.finrank ℚ E * n)) (a : ReturnedFactors U t hm) :
    Q.ReturnedParity U t hm i hD a nfun := by
  obtain ⟨Q₀⟩ := WittQuadratic.nonempty Wc θ τ₀ hu
  have heq : Q.fieldOrder D U i t hD = Q₀.fieldOrder D U i t hD := by
    unfold fieldOrder
    rw [Q.embedding_eq Q₀]
  unfold ReturnedParity
  rw [heq, propext (matchingComparison_fixed θ τ₀)]
  exact Q₀.returned_field_order i t hm hD hreg hi h he a

end WittQuadratic
namespace VirtualReference
local notation "κ" => LocalResidueClosure v.1
local notation "F" => FractionRing (WittVector p κ)
local notation "g" => (⟨(D.rationalInvolution.underlyingUnit t.rational : A),
  Algebra.self_mem_adjoin_singleton _ _⟩ : S)
variable (Z : VirtualReference C P v r hAway t.rational)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    [CharP (LocalResidueClosure v.1) p] [PerfectRing (LocalResidueClosure v.1) p]
    [IsAlgClosed (LocalResidueClosure v.1)]
    (d : VirtualDieudonne.FiniteSource p (LocalResidueClosure v.1)) (cD : d.D.CoherentDual)
    (b : VirtualChange (D := D) t.rational)
local notation "Δd" => d.withDual cD
local notation "i" => unramified U κ
local notation "ε" => (i).embedding
private local instance : Algebra J F := (ε).toAlgebra

include hm in
/-- For every supplied paired frame, choose a compatible CM lift and produce an
away change satisfying the local norm comparison. -/
theorem exists_normComparison (hindex : VirtualCMModel.GeometricPeriodIndexStatement)
    (hD : D.IsDivision) (ha : VirtualReferenceConditions (D := D) U t.rational)
    (he : Even (Module.finrank ℚ E * n)) (hu : IsUnramifiedAt (rationalPrimePlace p) K)
    (hco : HasVirtualCocharacter U B C.hodgeFunction t.delta)
    (q : PairedFrame C U t (Δd) (weilTowerIso P Z.X.dualWitness (Δd))
      (Z.X.changeForm (Z.ρ b.val.val)) Z.X.action Z.X.frobenius) :
    ∃ b₀ : VirtualChange (D := D) t.rational,
      Nonempty (RationalAwayFrame t Z compatibility b₀) ∧
      (b.EvenAt L ℚ_[p] 1 ↔ (b₀.EvenAt L ℚ_[p] 1 ↔ b₀.EvenAt L ℝ 1)) := by
  have huL : IsUnramifiedAt (rationalPrimePlace p) L := isUnramifiedAt_subfield hu
  obtain ⟨Wc, hi⟩ := WittClosure.exists_extension (k := κ) U.embedding (ε) (i).scalars
  obtain ⟨Q⟩ := WittQuadratic.nonempty Wc (θ').toRingHom τ₀ huL
  obtain ⟨a⟩ := ReturnedFactors.nonempty U t hm hD ha.2.2.1
  have hr := Q.returnedParity_matching U t hm (i) hD ha.2.2.1 hi huL hco he a
  let := D.finite
  let := D.similitudeSubfieldField t.rational hD
  let := D.similitudeSubfieldBaseAlgebra t.rational
  let : NumberField (S) := NumberField.of_module_finite K _
  let := virtualFieldCM D C hD t.rational ha.2.1
  let I := diagonalImage t Z hD
  obtain ⟨T⟩ := nonempty_virtualCMModel D C hD U t.rational (θ') ha
  let := (Wc.traitResidue T.trait).toAlgebra
  obtain ⟨e⟩ := Z.nonempty_cmDiagonalIsogeny hD I (θ') ha.2.1 ha.2.2.1 T
  exact exists_cmNormComparison U t hm Z compatibility d cD b hindex hD ha he huL Q q a hr I T rfl e

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
