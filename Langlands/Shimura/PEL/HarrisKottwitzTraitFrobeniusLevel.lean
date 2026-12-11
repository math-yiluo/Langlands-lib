import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualAway

/-! # Virtual Frobenius and pulled-back away levels -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.PEL.HarrisKottwitz

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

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
    {P : Prerequisites.{0}} {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)}
    {U W V : TameLevel D p}
    {RW : IntegralRepresentation Dat P hAway compatibility W} {a b : W ⟶ U} {m : ℕ}
    {y : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW a b (traitGeometricFrobenius v m) y)

local notation "c" => traitAwayPoint v
local notation "S" => (traitGeometricBase v).obj.left
local notation "s" => (traitGeometricBase v).obj.hom
local notation "σ" => (traitGeometricFrobenius v m).hom.left
local notation "hσ" => Over.w (traitGeometricFrobenius v m).hom
local notation "X₀" => t.representative.tuple
local notation "O" => (fun r : ℕ => r.Coprime p)
local notation "f" => Tate.rationalMap (Over.mk (c).hom) O t.traitRelativeFrobenius

private theorem traitRelativeFrobenius_orbit_pullback (η : (X₀).AwayLevel hAway compatibility V) :
    TameOrbit.postcomp f (η.orbit c) = (η.pullbackOver σ hσ).orbit c := by
  let i : (S) ≅ (S) := Scheme.Spec.mapIso (traitResidueFrobenius v m).toCommRingCatIso.op
  let e : Over.mk (((c).comp σ).hom) ≅ Over.mk ((c).hom) :=
    Over.isoMk i (by change σ ≫ 𝟙 S = 𝟙 S ≫ σ; simp)
  let γ : fiberFunctor (c).hom (c).finiteFibers ≅
      fiberFunctor ((c).comp σ).hom ((c).comp σ).finiteFibers :=
    fiberFunctorPointIso e.symm
  change _ = TameOrbit.postcomp ((X₀).awayTateComparison σ hσ c).symm (η.orbit ((c).comp σ))
  rw [← η.transport γ, TameOrbit.postcomp_comp]
  congr 1
  funext x
  apply ((X₀).awayTateComparison σ hσ c).injective
  change Tate.rationalBaseChange σ (X₀).abelian (Over.mk (c).hom) O (f x) =
    ((X₀).awayTateComparison σ hσ c) (((X₀).awayTateComparison σ hσ c).symm
      ((X₀).awayPath γ x))
  rw [LinearEquiv.apply_symm_apply, traitRelativeFrobenius, Tate.rationalBaseChange_relativeFrobenius]
  unfold awayPath
  dsimp only [γ]
  rw [Tate.rationalTransport_pointIso]
  congr 1
  apply congrArg (Tate.rationalTestRestrict (X₀).abelian O)
  apply Over.OverMorphism.ext
  have hw (k : Over.mk (((c).comp σ).hom) ⟶ Over.mk ((c).hom)) : k.left = σ := by
    have hk := Over.w k
    let k' : S ⟶ S := k.left
    change k' ≫ 𝟙 S = 𝟙 S ≫ σ at hk
    exact (Category.comp_id k').symm.trans (hk.trans (Category.id_comp σ))
  exact (hw _).trans (hw _).symm

/-- Relative Frobenius transports any away level orbit to its pullback, before applying
the tuple isomorphism in virtual Frobenius. -/
theorem traitFrobenius_orbit_pullback (η : (X₀).AwayLevel hAway compatibility V) :
    TameOrbit.postcomp t.traitFrobeniusAwayMap (η.orbit c) =
      TameOrbit.postcomp (t.virtualIso.tupleIso.awayMap c) ((η.pullbackOver σ hσ).orbit c) := by
  rw [← t.traitRelativeFrobenius_orbit_pullback η, TameOrbit.postcomp_comp]
  congr 1
  funext x
  unfold traitFrobeniusAwayMap PrimeToPIso.awayMap
  rw [t.traitFrobeniusIso_hom]
  change (Tate.rationalHomMap (Over.mk (c).hom) O
    (Rationalization.comp _ _ _ (homToHom0 t.traitRelativeFrobenius)
      (homPToHom0 p _ _ t.virtualIso.tupleIso.iso.hom))) x = _
  rw [Tate.rationalHomMap_comp]
  change (Tate.rationalHomMap (Over.mk (c).hom) O
      (homPToHom0 p _ _ t.virtualIso.tupleIso.iso.hom))
    (Tate.rationalHomMap (Over.mk (c).hom) O (Rationalization.ofHom t.traitRelativeFrobenius) x) = _
  rw [Tate.rationalHomMap_ofHom]
  rfl

private def levelIsoOfOrbitAt {X Y : HarrisKottwitzPrimeLocalTuple Dat P s}
    {η : X.AwayLevel hAway compatibility V} {ξ : Y.AwayLevel hAway compatibility V}
    (e : PrimeToPIso X Y)
    (hc : TameOrbit.postcomp (e.awayMap c) (η.orbit c) = ξ.orbit c) :
    WithAwayLevel.Iso (WithAwayLevel.mk X η) (WithAwayLevel.mk Y ξ) where
  tupleIso := e
  orbit_eq d := by
    let γ : fiberFunctor (c).hom (c).finiteFibers ≅ fiberFunctor d.hom d.finiteFibers :=
      Classical.choice (geometricPathExists (c).hom d.hom (c).finiteFibers d.finiteFibers)
    have he : e.awayMap d ∘ X.awayPath γ = Y.awayPath γ ∘ e.awayMap c := by
      funext x
      exact (Tate.rationalTransport_homMap torsionFiniteEtale O (awayIndex_isUnit s)
        (homPToHom0 p _ _ e.iso.hom) γ x).symm
    change TameOrbit.postcomp (e.awayMap d) (η.orbit d) = ξ.orbit d
    rw [← η.transport γ, TameOrbit.postcomp_comp, he, ← TameOrbit.postcomp_comp, hc, ξ.transport γ]

set_option maxHeartbeats 4000000 in
/-- An identity-point orbit equation for virtual Frobenius lifts the tuple isomorphism
to the specified levels. -/
def traitFrobeniusLevelIso (η ξ : (X₀).AwayLevel hAway compatibility V)
    (hηξ : TameOrbit.postcomp t.traitFrobeniusAwayMap (η.orbit c) = ξ.orbit c) :
    WithAwayLevel.Iso
      (WithAwayLevel.mk ((X₀).pullbackOver σ hσ) (η.pullbackOver σ hσ))
      (WithAwayLevel.mk (X₀) ξ) := by
  let e := t.virtualIso.tupleIso
  dsimp only [WithAwayLevel.pullbackOver, WithAwayLevel.translate] at e
  have hc := (t.traitFrobenius_orbit_pullback η).symm.trans hηξ
  dsimp only [WithAwayLevel.pullbackOver, WithAwayLevel.translate] at hc
  exact levelIsoOfOrbitAt (η := η.pullbackOver σ hσ) (ξ := ξ) e hc

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation.FixedTuple
