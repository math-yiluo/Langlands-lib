import Langlands.Shimura.PEL.HarrisKottwitzFixedTupleIso
import Langlands.Shimura.PEL.HarrisKottwitzTraitFixedPointHom

/-!
# Virtual tuples at Harris trait fixed points
-/

open CategoryTheory AlgebraicGeometry Opposite NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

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
    {S : PrimeLocalBases K p} {U W : TameLevel D p}

namespace IntegralRepresentation

private def componentIso [ConnectedSpace S.obj.left]
    (c : _root_.ConnectedComponents S.obj.left) : S.component c ≅ S :=
  ObjectProperty.isoMk _ (Over.isoMk
    (Langlands.AlgebraicGeometry.componentInclusionIso S.obj.left c) (by
      rw [Langlands.AlgebraicGeometry.componentInclusionIso_hom]
      rfl))

omit [IsTotallyComplex K] in
private theorem componentIso_hom [ConnectedSpace S.obj.left]
    (c : _root_.ConnectedComponents S.obj.left) :
    (componentIso c).hom = S.componentInclusion c := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  exact Langlands.AlgebraicGeometry.componentInclusionIso_hom S.obj.left c

/-- A representative over the connected test scheme together with the prime-to-`p`
isomorphism of translated tuples that witnesses the fixed-point equation. -/
structure FixedTuple
    (RW : IntegralRepresentation Dat P hAway compatibility W)
    (a b : W ⟶ U) (φ : S ⟶ S) (y : S ⟶ RW.scheme) where
  representative :
    WithAwayLevel (Dat := Dat) (P := P) (s := S.obj.hom) hAway compatibility W
  represents (c : _root_.ConnectedComponents S.obj.left) :
    let k := S.componentInclusion c
    Quotient.mk _ (representative.pullbackOver k.hom.left (Over.w k.hom)) =
      RW.represents.hom.app (op S) (ULift.up y) c
  virtualIso : WithAwayLevel.Iso
    ((representative.translate b).pullbackOver φ.hom.left (Over.w φ.hom))
    (representative.translate a)

/-- Choose a representative on the sole component and transport the fixed tuple
and its localized isomorphism to the test scheme. -/
def fixedTupleOfLegEquality [ConnectedSpace S.obj.left]
    (RW : IntegralRepresentation Dat P hAway compatibility W)
    (RU : IntegralRepresentation Dat P hAway compatibility U)
    (a b : W ⟶ U) (φ : S ⟶ S) (y : S ⟶ RW.scheme)
    (hU : TameLevelSufficientlySmall D p U)
    (hy : y ≫ RW.levelMap a RU = φ ≫ y ≫ RW.levelMap b RU) :
    FixedTuple RW a b φ y := by
  let c : _root_.ConnectedComponents S.obj.left := Classical.choice inferInstance
  let q := RW.represents.hom.app (op S) (ULift.up y) c
  let x := Quotient.out q
  have hx : Quotient.mk _ x = q := Quotient.out_eq q
  let φc := PrimeLocalBases.componentHomTo φ c c (Subsingleton.elim _ _)
  let e : WithAwayLevel.Iso
      ((x.translate b).pullbackOver φc.hom.left (Over.w φc.hom)) (x.translate a) :=
    Classical.choose ((RW.levelMap_eq_precomp_iff_existsUnique_iso RU a b φ y c x hU hx).mp hy).exists
  let i := componentIso c
  have hi : i.hom = S.componentInclusion c := componentIso_hom c
  let x' := x.pullbackOver i.inv.hom.left (Over.w i.inv.hom)
  refine ⟨x', ?_, ?_⟩
  · intro d
    have hd : d = c := Subsingleton.elim _ _
    subst d
    change Quotient.mk _ (x'.pullbackOver (S.componentInclusion c).hom.left
      (Over.w (S.componentInclusion c).hom)) = q
    rw [← hi, ← hx]
    apply Quotient.sound
    refine ⟨(x.pullbackCompIso i.inv.hom.left i.hom.hom.left
      (Over.w i.inv.hom) (Over.w i.hom.hom)).symm.trans ?_⟩
    have hId := congrArg (fun k : S.component c ⟶ S.component c =>
      x.pullbackOver k.hom.left (Over.w k.hom)) i.hom_inv_id
    change WithAwayLevel.Iso
      (x.pullbackOver (i.hom ≫ i.inv).hom.left (Over.w (i.hom ≫ i.inv).hom)) x
    rw [hId]
    exact x.pullbackIdIso
  · have hcomm : φc ≫ i.hom = i.hom ≫ φ := by
      rw [hi]
      apply ObjectProperty.hom_ext
      apply Over.OverMorphism.ext
      exact Langlands.AlgebraicGeometry.componentHomTo_ι φ.hom.left c c (Subsingleton.elim _ _)
    have hcommInv : φ ≫ i.inv = i.inv ≫ φc := by
      apply (cancel_mono i.hom).mp
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hcomm,
        Iso.inv_hom_id_assoc]
    have hsource := congrArg (fun k : S ⟶ S.component c =>
      (x.translate b).pullbackOver k.hom.left (Over.w k.hom)) hcommInv
    change WithAwayLevel.Iso ((x'.translate b).pullbackOver φ.hom.left
      (Over.w φ.hom)) (x'.translate a)
    dsimp only [x']
    rw [← x.pullbackOver_translate b i.inv.hom.left (Over.w i.inv.hom),
      ← x.pullbackOver_translate a i.inv.hom.left (Over.w i.inv.hom)]
    refine ((x.translate b).pullbackCompIso i.inv.hom.left φ.hom.left
      (Over.w i.inv.hom) (Over.w φ.hom)).symm.trans
      (WithAwayLevel.Iso.trans ?_ (e.pullbackOver i.inv.hom.left (Over.w i.inv.hom)))
    change WithAwayLevel.Iso
      ((x.translate b).pullbackOver (φ ≫ i.inv).hom.left (Over.w (φ ≫ i.inv).hom)) _
    rw [hsource]
    exact (x.translate b).pullbackCompIso φc.hom.left i.inv.hom.left
      (Over.w φc.hom) (Over.w i.inv.hom)

variable (v : FinitePlacesAbove K (rationalPrimePlace p))
    (RW : IntegralRepresentation Dat P hAway compatibility W)
    (RU : IntegralRepresentation Dat P hAway compatibility U)
    (a b : W ⟶ U) (m : ℕ)

local notation "geo" f:max => geometricLevelMap v (traitLevelMap v (RW.levelMap f RU))

/-- The prime-to-`p` isomorphism attached to a geometric fixed point goes
from the arithmetic Frobenius pullback of the second translate to the first
translate over the local residue closure. -/
def traitVirtualTuple (hU : TameLevelSufficientlySmall D p U)
    (z : fixedPoints (placeGeometricSpecialToResidueClosure v.1 (traitModel v RU.scheme).hom)
      (geo a) (geo b) (placeGeometricSpecialFrobenius v.1 (traitModel v RU.scheme).hom m)) :
    FixedTuple RW a b (traitGeometricFrobenius v m)
      (traitFixedPointHomEquiv v (RW.levelMap a RU) (RW.levelMap b RU) m z).1 :=
  let y := traitFixedPointHomEquiv v (RW.levelMap a RU) (RW.levelMap b RU) m z
  RW.fixedTupleOfLegEquality RU a b (traitGeometricFrobenius v m) y.1 hU y.2

end IntegralRepresentation

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
