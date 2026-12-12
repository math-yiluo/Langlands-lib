import Langlands.AbelianScheme.PDivisibleGroupBaseChange
import Langlands.AbelianScheme.PDivisibleGroupPrimeLocal
import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualFrobenius

/-! # The p-divisible tower at a Harris trait fixed point -/

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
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

local notation "κ" => LocalResidueClosure v.1
local notation "R" => CommRingCat.of κ
local notation "σ" => (traitGeometricFrobenius v m).hom.left
local notation "B₀" => t.representative.tuple.abelian
local notation "B₁" => (baseChange σ).obj B₀
local notation "G₀" => (B₀).pDivisibleGroup p
local notation "FrobAlg" => (traitResidueFrobenius v m).toRingHom.toAlgebra
local notation "Q" => rationalPDivisibleGroupFunctor R p
local notation "T" => primeLocalPDivisibleGroupFunctor R p

/-- The prime-to-p isomorphism of translated tuples acts integrally on the kernel towers. -/
def traitPrimeLocalTowerIso : (B₁).pDivisibleGroup p ≅ G₀ :=
  (T).mapIso t.virtualIso.tupleIso.iso

/-- The identification from the Frobenius pullback of the tower to the original tower. -/
def traitTwistedTowerIso :
    letI := FrobAlg
    (G₀).baseChange (S := κ) ≅ G₀ := by
  letI := FrobAlg
  exact pDivisibleGroupBaseChangeIso p B₀ ≪≫ t.traitPrimeLocalTowerIso

/-- Relative Frobenius of the fixed tuple, expressed in the pullback of its kernel tower. -/
def traitRelativeTowerFrobenius :
    letI := FrobAlg
    G₀ ⟶ (G₀).baseChange (S := κ) := by
  letI := FrobAlg
  exact (pDivisibleGroupFunctor R p).map t.traitRelativeFrobenius ≫
    (pDivisibleGroupBaseChangeIso (S := κ) p B₀).inv

/-- The virtual Frobenius on the rational kernel tower. -/
def traitTowerFrobeniusIso : PDivisibleGroup.QuasiIsogeny G₀ G₀ :=
  (Q).mapIso t.traitFrobeniusIso

private theorem traitTowerFrobeniusIso_hom_eq_primeLocal :
    t.traitTowerFrobeniusIso.hom =
      PDivisibleGroup.RationalHom.ofHom
        ((pDivisibleGroupFunctor R p).map t.traitRelativeFrobenius ≫ t.traitPrimeLocalTowerIso.hom) := by
  let e := t.virtualIso.tupleIso.iso
  let Qₚ := primeToPRationalization p (Spec R)
  change (Q).map t.traitFrobeniusIso.hom = _
  rw [t.traitFrobeniusIso_hom]
  change (Q).map ((homToHom0 t.traitRelativeFrobenius :
    Rationalization.of B₀ ⟶ Rationalization.of B₁) ≫ Qₚ.map e.hom) = _
  rw [Functor.map_comp, rationalPDivisibleGroupFunctor_map_homToHom0,
    rationalPDivisibleGroupFunctor_map_primeToPRationalization]
  exact (PDivisibleGroup.RationalHom.ofHom_comp
    ((pDivisibleGroupFunctor R p).map t.traitRelativeFrobenius) t.traitPrimeLocalTowerIso.hom).symm

/-- The rational Frobenius is induced by relative Frobenius followed by the
integral identification of the Frobenius pullback. -/
theorem traitTowerFrobeniusIso_hom_eq :
    t.traitTowerFrobeniusIso.hom =
      PDivisibleGroup.RationalHom.ofHom
        (t.traitRelativeTowerFrobenius ≫ t.traitTwistedTowerIso.hom) := by
  let := FrobAlg
  let F : G₀ ⟶ (B₁).pDivisibleGroup p :=
    (pDivisibleGroupFunctor R p).map t.traitRelativeFrobenius
  let g : (B₁).pDivisibleGroup p ⟶ G₀ := t.traitPrimeLocalTowerIso.hom
  let c : (G₀).baseChange (S := κ) ≅ (B₁).pDivisibleGroup p :=
    pDivisibleGroupBaseChangeIso (S := κ) p B₀
  have hcancel : t.traitRelativeTowerFrobenius ≫ t.traitTwistedTowerIso.hom = F ≫ g := by
    change (F ≫ c.inv) ≫ (c.hom ≫ g) = F ≫ g
    rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact t.traitTowerFrobeniusIso_hom_eq_primeLocal.trans
    (congrArg (PDivisibleGroup.RationalHom.ofHom (G := G₀) (H := G₀)) hcancel.symm)

/-- The rational coefficient algebra acts on the rational kernel tower. -/
def traitRationalTowerAction :
    A →ₐ[ℚ] CategoryTheory.End (PDivisibleGroup.RationalCategory.of G₀) :=
  (Rationalization.liftEnd
    (pDivisibleGroupFunctor R p ⋙ PDivisibleGroup.RationalCategory.inclusion) B₀).comp
      t.representative.tuple.rationalAction

theorem traitTowerFrobenius_commute (r : A) :
    Commute (CategoryTheory.End.of t.traitTowerFrobeniusIso.hom) (t.traitRationalTowerAction r) :=
  (t.traitFrobenius_commute r).map ((Q).mapEnd (X := Rationalization.of B₀))

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation.FixedTuple
