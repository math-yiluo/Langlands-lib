import Langlands.Shimura.PEL.HarrisKottwitzVirtualPeriodEquation
import Langlands.Shimura.PEL.HarrisKottwitzVirtualIndexedRow
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMDiagonalFrame
import Langlands.Shimura.PEL.HarrisKottwitzVirtualComponentPair

/-! # Local norm comparison from a CM lift of the diagonal -/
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
open KottwitzDual KottwitzUnramified VirtualWitt VirtualDatum
open Langlands.CentralSimple
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
set_option maxRecDepth 5500
local notation "Φ" => harrisCMSection E (algebraMap L K) τ₀
local notation "S" => D.similitudeSubfield t.rational
local notation "J" => U.field.Carrier
local notation "w" => t.normConjugator U hm

/-- Orders required of the two returned factors, expressed using the selected
embedding into the Witt fractions. -/
def WittQuadratic.ReturnedParity {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {Wc : WittClosure p k} {θ : ℂ →+* PadicAlgCl p} (Q : WittQuadratic Wc θ τ₀)
    (i : PeriodicEmbedding p k U.frobenius r) (hD : D.IsDivision)
    (a : ReturnedFactors U t hm) (nfun : (K →+* ℂ) → ℕ) : Prop :=
  let o := Q.fieldOrder D U i t hD
  let H := ∑ s, (nfun (Φ s) : ℤ)
  let split := frobeniusPerm L p θ τ₀ = τ₀
  (split → o a.frob.val = -H) ∧ (¬split → Even (o a.frob.val + H + o a.pair.val))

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

/-- For a paired frame and compatible CM period data, the rational away change
satisfies the norm comparison with the given change at `p`. -/
theorem exists_cmNormComparison (hindex : VirtualCMModel.GeometricPeriodIndexStatement)
    (hD : D.IsDivision) (ha : VirtualReferenceConditions (D := D) U t.rational)
    (he : Even (Module.finrank ℚ E * n)) (hu : IsUnramifiedAt (rationalPrimePlace p) L)
    {θ : ℂ ≃+* PadicAlgCl p} {Wc : WittClosure p κ} (Q : WittQuadratic Wc θ.toRingHom τ₀)
    (q : PairedFrame C U t (Δd) (weilTowerIso P Z.X.dualWitness (Δd))
      (Z.X.changeForm (Z.ρ b.val.val)) Z.X.action Z.X.frobenius)
    (a : ReturnedFactors U t hm) (hr : Q.ReturnedParity U t hm (i) hD a C.hodgeFunction)
    (I : RationalIdempotentImage (Z.diagonalEnd hD)) :
    letI := D.finite
    letI := D.similitudeSubfieldField t.rational hD
    letI := D.similitudeSubfieldBaseAlgebra t.rational
    letI : NumberField (S) := NumberField.of_module_finite K _
    letI := virtualFieldCM D C hD t.rational ha.2.1
    ∀ (T : VirtualCMModel θ r g) [Algebra (ResidueField T.trait.R) κ],
      algebraMap (ResidueField T.trait.R) κ = Wc.traitResidue T.trait →
      Z.DiagonalIsogeny hD I (T.geometric κ) (T.geometricAction κ) →
      ∃ b₀ : VirtualChange (D := D) t.rational,
        Nonempty (RationalAwayFrame t Z compatibility b₀) ∧
        (b.EvenAt L ℚ_[p] 1 ↔ (b₀.EvenAt L ℚ_[p] 1 ↔ b₀.EvenAt L ℝ 1)) := by
  let alg : Algebra ℚ (S) := inferInstance
  obtain ⟨t₀, ht₀⟩ := VirtualForms.exists_diagonalFunctional D t.rational C hD
  obtain ⟨u⟩ := complexExponentialStatement
  let := D.finite
  let := D.similitudeSubfieldField t.rational hD
  let := D.similitudeSubfieldBaseAlgebra t.rational
  let : NumberField (S) := NumberField.of_module_finite K _
  let := virtualFieldCM D C hD t.rational ha.2.1
  intro T _ hres e
  obtain ⟨H⟩ := CMTraceBasis.nonempty (S)
  have hdata := exists_indexedRow t Z compatibility hD hindex d cD I θ U ha he u t₀ ht₀ T e H
  refine hdata.elim fun b₀ h₁ => h₁.elim fun f h₂ => h₂.elim fun Ω h₃ => h₃.elim fun c hc => ?_
  refine ⟨b₀, hc.1.1, ?_⟩
  have hpair := Q.pair_norm_order D U (i) t hm hD ha.2.2.1 a
  have hz := ((a.pair.isUnit.map (Algebra.norm J)).map (ε)).ne_zero
  refine PeriodEquation.evenAt hD θ.toRingHom τ₀ hu b b₀ hc.1.2 hz hpair ?_
  let : Algebra L S := Algebra.compHom (S) (algebraMap L K)
  let : IsScalarTower L K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hdeg := WittQuadratic.regular_field_degree D U t hD ha.2.2.1
  have he' : Even (Module.finrank ℚ E * Module.finrank K (S)) := by rw [hdeg]; exact he
  let τ : (S) →+* ℂ := Classical.choice inferInstance
  have hi (x : S) : (IsCMField.complexConj (S) x : A) = D.involution (x : A) := by
    have hs : IsCMField.complexConj (S) x = D.similitudeSubfieldInvolution t.rational hD x := by
      apply τ.injective
      rw [IsCMField.complexEmbedding_complexConj, virtualReferenceConjugation D C hD t.rational ha.2.1]
    rw [hs]; rfl
  let Y := T.geometricPolarization κ P
  let μ := Y.W.cmAverage P (T.geometricAction κ) (homToHom0 Y.lam) H
  exact Q.periodEquation C T P u H d cD f Ω alg he' hc.2.2.2.1
    (e.cmFrame U t hm (Δd) q) (e.cmFrame_action U t hm (Δd) q)
    (e.cmFrame_separates U t hm (Δd) q ha.2.2.1) hres a.frob.val
    (e.cmFrame_frobenius U t hm (Δd) q a) _ hr b.val.val c b₀.val.val hc.2.1 a.pair.val
    q.d (S).val.toRingHom hi t₀.val hc.2.2.2.2 (VirtualForms.inclusion D t.rational J)
    (VirtualForms.inclusion_tmul D t.rational J) (w).inv a.pair_eq
    (e.cmFrame_factor U t hm (Δd) q Y.W t₀.val c μ hc.2.2.1)

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
