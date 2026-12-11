import Langlands.AbelianScheme.Tate.RelativeFrobenius
import Langlands.Shimura.PEL.HarrisKottwitzLefschetzResidueFields
import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualFrobenius

/-!
# Virtual Frobenius on the away level of a Harris trait fixed point
-/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale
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

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation

section TraitPoint

variable {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] (v : FinitePlacesAbove K (rationalPrimePlace p))

local notation "S" => (traitGeometricBase v).obj.left
local notation "κ" => LocalResidueClosure v.1

/-- The identity point of the spectrum of the local residue closure. -/
def traitAwayPoint : HarrisGeometricPoint S := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
  exact ⟨κ, 𝟙 _⟩

variable (m : ℕ)
local notation "σ" => (traitGeometricFrobenius v m).hom.left
local notation "c" => traitAwayPoint v

private def traitFrobeniusPointIso :
    Over.mk ((c).hom) ≅ Over.mk (((c).comp σ).hom) := by
  let i : S ≅ S := Scheme.Spec.mapIso (traitResidueFrobenius v m).toCommRingCatIso.op
  let e : Over.mk (((c).comp σ).hom) ≅ Over.mk ((c).hom) :=
    Over.isoMk i (by change σ ≫ 𝟙 S = 𝟙 S ≫ σ; simp)
  exact e.symm

private theorem traitFrobeniusPointIso_inv_left :
    (traitFrobeniusPointIso v m).inv.left = σ := rfl

private def traitFrobeniusPath :
    fiberFunctor (c).hom (c).finiteFibers ≅
      fiberFunctor ((c).comp σ).hom ((c).comp σ).finiteFibers :=
  fiberFunctorPointIso (traitFrobeniusPointIso v m)

end TraitPoint

namespace FixedTuple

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

local notation "X₀" => t.representative.tuple
local notation "σ" => (traitGeometricFrobenius v m).hom.left
local notation "hσ" => (Over.w (traitGeometricFrobenius v m).hom)
local notation "c" => traitAwayPoint v
local notation "O" => (fun r : ℕ => Nat.Coprime r p)

/-- The action of virtual Frobenius on the actual rational away Tate module. -/
def traitFrobeniusAwayMap : (X₀).AwayTate c →ₗ[ℚ] (X₀).AwayTate c :=
  Tate.rationalHomMap (Over.mk (c).hom) O t.traitFrobeniusIso.hom

private theorem traitRelativeFrobenius_away (x : (X₀).AwayTate c) :
    ((X₀).awayTateComparison σ hσ c)
      (Tate.rationalMap (Over.mk (c).hom) O t.traitRelativeFrobenius x) =
    (X₀).awayPath (traitFrobeniusPath v m) x := by
  change Tate.rationalBaseChange σ (X₀).abelian (Over.mk (c).hom) O
    (Tate.rationalMap (Over.mk (c).hom) O t.traitRelativeFrobenius x) = _
  rw [traitRelativeFrobenius, Tate.rationalBaseChange_relativeFrobenius]
  unfold awayPath traitFrobeniusPath
  rw [Tate.rationalTransport_pointIso]
  congr 1
  apply congrArg (Tate.rationalTestRestrict (X₀).abelian O)
  apply Over.OverMorphism.ext
  rw [traitFrobeniusPointIso_inv_left]
  have he {f : Over.mk (((c).comp σ).hom) ⟶ Over.mk ((c).hom)} : f.left = σ := by
    have hw := Over.w f
    change f.left ≫ 𝟙 _ = 𝟙 _ ≫ σ at hw
    simpa only [Category.comp_id, Category.id_comp] using hw
  exact he

private theorem traitFrobeniusAwayMap_eq (x : (X₀).AwayTate c) :
    t.traitFrobeniusAwayMap x =
      t.virtualIso.tupleIso.awayMap c
        (((X₀).awayTateComparison σ hσ c).symm ((X₀).awayPath (traitFrobeniusPath v m) x)) := by
  unfold traitFrobeniusAwayMap PrimeToPIso.awayMap
  rw [t.traitFrobeniusIso_hom]
  change (Tate.rationalHomMap (Over.mk (c).hom) O
    (Rationalization.comp _ _ _ (homToHom0 t.traitRelativeFrobenius)
      (homPToHom0 p _ _ t.virtualIso.tupleIso.iso.hom))) x = _
  rw [Tate.rationalHomMap_comp]
  change (Tate.rationalHomMap (Over.mk (c).hom) O
      (homPToHom0 p _ _ t.virtualIso.tupleIso.iso.hom))
    (Tate.rationalHomMap (Over.mk (c).hom) O (Rationalization.ofHom t.traitRelativeFrobenius) x) = _
  rw [Tate.rationalHomMap_ofHom, ← t.traitRelativeFrobenius_away, LinearEquiv.symm_apply_apply]

/-- On the translated level orbits, the virtual Frobenius sends the second leg to the
first leg, with the Tate action at the identity point of the residue closure. -/
theorem traitFrobenius_translatedOrbit :
    TameOrbit.postcomp t.traitFrobeniusAwayMap ((t.representative.translate b).level.orbit c) =
      (t.representative.translate a).level.orbit c := by
  have he := t.virtualIso.orbit_eq c
  change TameOrbit.postcomp (t.virtualIso.tupleIso.awayMap c)
    (TameOrbit.postcomp ((X₀).awayTateComparison σ hσ c).symm
      ((t.representative.translate b).level.orbit ((c).comp σ))) = _ at he
  rw [← (t.representative.translate b).level.transport (traitFrobeniusPath v m),
    TameOrbit.postcomp_comp, TameOrbit.postcomp_comp] at he
  rw [← he]
  congr 1
  exact funext t.traitFrobeniusAwayMap_eq

end FixedTuple

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
