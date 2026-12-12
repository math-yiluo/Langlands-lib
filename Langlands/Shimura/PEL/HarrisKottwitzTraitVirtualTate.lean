import Langlands.AbelianVariety.FiniteField.RationalTateIntertwinerTransport
import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius

/-! # The rational Tate centralizer of a Harris virtual Frobenius -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.AbelianScheme.Tate.PrimeAdic Langlands.AbelianVariety
open scoped TensorProduct

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation.FixedTuple

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U W : TameLevel D p}
    {v : FinitePlacesAbove K (rationalPrimePlace p)}
    {RW : IntegralRepresentation Dat P hAway compatibility W} {a b : W ⟶ U} {m : ℕ}
    {y : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW a b (traitGeometricFrobenius v m) y)
    (ℓ : ℕ) [Fact ℓ.Prime]

local notation "k₀" => ResidueField (CMIntegralTraitRing v.1)
local notation "κ" => LocalResidueClosure v.1
local notation "Sκ" => Spec (CommRingCat.of κ)
local notation "B₀" => t.representative.tuple.abelian
local notation "test" => Over.mk (𝟙 Sκ)

omit [IsTotallyComplex K] in
private theorem traitResidueCharP : CharP k₀ p := by
  let _ := v.2
  have hp : ringChar k₀ = p := (placeResidueField_ringChar v.1).trans
    ((residueCharacteristic_eq_of_liesOver (rationalPrimePlace p) v.1).trans
      (residueCharacteristic_eq_of_natCast_mem Fact.out (natCast_mem_rationalPrimePlace p)))
  exact Eq.mp (congrArg (CharP k₀) hp) (ringChar.charP k₀)

private theorem isUnit_traitFrobenius : IsUnit t.traitFrobenius :=
  ⟨(Aut.unitsEndEquivAut (X := Rationalization.of B₀)).symm (Aut.of t.traitFrobeniusIso), rfl⟩

set_option maxHeartbeats 500000 in
private theorem traitVirtualTateCentralizer_le_range (hm : 0 < m) (hℓ : (ℓ : κ) ≠ 0) :
    linearIntertwiners (rationalEndAction (test) ℓ B₀ t.traitFrobenius)
        (rationalEndAction (test) ℓ B₀ t.traitFrobenius) ≤
      (extendRationalTateHomMapAt B₀ B₀ ℓ (test)).range := by
  let _ := placeClosedResidueAlgebra v.1
  let _ := placeClosedResidue_isAlgClosure v.1
  let _ : CharP k₀ p := traitResidueCharP (v := v)
  obtain ⟨F, hF, B, i, hi⟩ := t.exists_traitPrimeLocalFrobenius_finiteModel hm
  let _ : Finite F := hF
  let _ : IsAlgClosure F κ := ⟨IsAlgClosure.isAlgClosed k₀, inferInstance⟩
  let _ : CharP F p := (Algebra.charP_iff k₀ F p).mp inferInstance
  have hx : IsUnit (endPToEnd0 p B₀ t.traitPrimeLocalFrobenius) :=
    Eq.mpr (congrArg IsUnit t.endPToEnd0_traitPrimeLocalFrobenius) (isUnit_traitFrobenius t)
  let R (x : End0 B₀) : Prop :=
    linearIntertwiners (rationalEndAction (test) ℓ B₀ x) (rationalEndAction (test) ℓ B₀ x) ≤
      (extendRationalTateHomMapAt B₀ B₀ ℓ (test)).range
  have hrange : R (endPToEnd0 p B₀ t.traitPrimeLocalFrobenius) :=
    linearIntertwiners_le_range_of_central_genuine_factor (F := F) (k := κ)
      ℓ p B₀ B i t.traitPrimeLocalFrobenius hx (ringChar.eq F p) hℓ hi
  exact Eq.mp (congrArg R t.endPToEnd0_traitPrimeLocalFrobenius) hrange

set_option maxHeartbeats 300000 in
/-- The virtual Frobenius centralizer of a fixed tuple has the Tate
comparison at every invertible prime of its geometric residue field. -/
def traitVirtualTateCentralizerEquiv (hm : 0 < m) (hℓ : (ℓ : κ) ≠ 0) :
    ℚ_[ℓ] ⊗[ℚ] rationalIntertwiners (A := B₀) (B := B₀) t.traitFrobenius t.traitFrobenius ≃ₗ[ℚ_[ℓ]]
      linearIntertwiners (rationalEndAction (test) ℓ B₀ t.traitFrobenius)
        (rationalEndAction (test) ℓ B₀ t.traitFrobenius) := by
  let _ := placeClosedResidueAlgebra v.1
  let _ := placeClosedResidue_isAlgClosure v.1
  let _ : IsAlgClosed κ := IsAlgClosure.isAlgClosed k₀
  exact rationalTateIntertwinersEquivOfRange (A := B₀) (B := B₀) t.traitFrobenius
    t.traitFrobenius (test) ℓ (extendRationalTateHomMapAt_injective_at_identity B₀ B₀ ℓ hℓ)
    (traitVirtualTateCentralizer_le_range t ℓ hm hℓ)

@[simp]
theorem traitVirtualTateCentralizerEquiv_tmul (hm : 0 < m) (hℓ : (ℓ : κ) ≠ 0)
    (c : ℚ_[ℓ]) (f : rationalIntertwiners (A := B₀) (B := B₀) t.traitFrobenius t.traitFrobenius) :
    (t.traitVirtualTateCentralizerEquiv ℓ hm hℓ (c ⊗ₜ[ℚ] f)).1 =
      c • rationalHomMap (test) ℓ f.1 :=
  rfl

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation.FixedTuple
