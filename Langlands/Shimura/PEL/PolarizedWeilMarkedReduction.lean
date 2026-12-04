import Langlands.Shimura.PEL.PolarizedWeilConstantReference

/-! # Transporting polarized marks to the Hodge reference -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2300000
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.PolarizedWeilLevel

variable (P : Prerequisites.{0})
  {D : Type} [Ring D] [Algebra ℚ D] [StarRing D]
  {S T Q : Scheme.{0}} [QuasiSeparatedSpace T] [QuasiSeparatedSpace S] [QuasiSeparatedSpace Q]
  (b : T ⟶ S) (i : Q ≅ T) {q : Q ⟶ S} (hq : i.hom ≫ b = q)

local notation "PObj" B => PolarizedAction P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality B D

variable (Y : PolarizedAction P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality T D)
  {B : AbelianScheme S}

private instance : Surjective i.hom := inferInstance

local notation "YQ" => polarizedPullbackSurjective P i.hom Y
local notation "B₀" => (baseChange q).obj B

variable (W : DualWitness ((baseChange q).obj B))
  (j : (baseChange q).obj B ≅ (baseChange i.hom).obj Y.actionObj.abelianScheme)

local notation "Z" => transportDvrGenericPolarizedAction P YQ B₀ W j
local notation "j₀" => (rationalization Q).mapIso j

variable (X : PolarizedAction P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality S D)

local notation "Xₛ" => X.actionObj.abelianScheme
local notation "Yₜ" => Y.actionObj.abelianScheme
local notation "X₀" => (baseChange q).obj Xₛ
local notation "Y₀" => (baseChange i.hom).obj Yₜ

/-- The bijection between rational marks at the residue polarized action and
rational marks at the chosen reference. -/
def polarizedReferenceMarkEquiv :
    (Rationalization.of ((baseChange b).obj Xₛ) ≅ Rationalization.of Yₜ) ≃
      (Rationalization.of X₀ ≅ Rationalization.of B₀) :=
  (rationalMarkChangeReductionEquiv b i hq _ _).trans
    { toFun := fun e => e ≪≫ (j₀).symm
      invFun := fun e => e ≪≫ j₀
      left_inv := fun e => by
        change (e ≪≫ (j₀).symm) ≪≫ j₀ = e
        rw [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
      right_inv := fun e => by
        change (e ≪≫ j₀) ≪≫ (j₀).symm = e
        rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] }

local notation "mark[" obj "]" => polarizedReferenceMarkEquiv P b i hq Y j obj

/-- Compare the two markings after the canonical comparison of the reduced bases. -/
theorem polarizedReferenceMarkEquiv_comp_iff (X' : PObj S)
    (e : Rationalization.of ((baseChange b).obj Xₛ) ≅ Rationalization.of Yₜ)
    (e' : Rationalization.of ((baseChange b).obj X'.actionObj.abelianScheme) ≅ Rationalization.of Yₜ)
    (f : Rationalization.of Xₛ ≅ Rationalization.of X'.actionObj.abelianScheme) :
    rationalBaseChangeIso q f ≪≫ mark[X'] e' = mark[X] e ↔ rationalBaseChangeIso b f ≪≫ e' = e := by
  change rationalBaseChangeIso q f ≪≫ rationalMarkChangeReduction b i hq e' ≪≫ (j₀).symm =
    rationalMarkChangeReduction b i hq e ≪≫ (j₀).symm ↔ _
  rw [← Iso.trans_assoc]
  refine Iff.trans ?_ (rationalMarkChangeReduction_comp_iff b i hq e e' f)
  constructor
  · intro h
    apply Iso.ext
    exact (cancel_mono (j₀).inv).mp (congrArg Iso.hom h)
  · intro h
    rw [h]

/-- Equivariance of a reference marking is equivalent to equivariance of
the marking in the original residue presentation. -/
theorem polarizedReferenceMarkEquiv_intertwines_iff
    (e : Rationalization.of ((baseChange b).obj Xₛ) ≅ Rationalization.of Yₜ) (a : D) :
    comp0 _ _ _ (rationalBaseChangeHom q (X.actionObj.action a).asHom) (mark[X] e).hom =
      comp0 _ _ _ (mark[X] e).hom ((Z).actionObj.action a).asHom ↔
    comp0 _ _ _ (rationalBaseChangeHom b (X.actionObj.action a).asHom) e.hom =
      comp0 _ _ _ e.hom (Y.actionObj.action a).asHom := by
  let eQ := rationalMarkChangeReduction b i hq e
  let d := transportDvrGenericActionIso P YQ B₀ W j
  change (rationalBaseChange q).map (X.actionObj.action a).asHom ≫ eQ.hom ≫ (j₀).inv =
    (eQ.hom ≫ (j₀).inv) ≫ ((Z).actionObj.action a).asHom ↔ _
  rw [← Category.assoc, Category.assoc eQ.hom]
  have hj : (j₀).inv ≫ ((Z).actionObj.action a).asHom =
      (rationalBaseChange i.hom).map (Y.actionObj.action a).asHom ≫ (j₀).inv :=
    (RationalAlgebraAction.intertwines d.inv a).symm
  rw [hj, ← Category.assoc, cancel_mono]
  exact rationalMarkChangeReduction_intertwines_iff b i hq e (X.actionObj.action a).asHom
    (Y.actionObj.action a).asHom

/-- The reference polarization and the residue polarization impose the same
rational multiple on a marked lift. -/
theorem polarizedReferenceMarkEquiv_multiple_iff
    (naturality : DualAbelianBaseChangeNaturalityStatement.{0})
    (V : DualWitness ((baseChange b).obj Xₛ))
    (e : Rationalization.of ((baseChange b).obj Xₛ) ≅ Rationalization.of Yₜ) (r : ℚ) :
    let WX := X.dualWitness P
    let WQ := WX.pullback P q
    WQ.rationalPullback P W (mark[X] e).hom (homToHom0 (Z).polarization) =
      r • homToHom0 (WX.pullbackMap P q WQ X.polarization) ↔
    V.rationalPullback P (Y.dualWitness P) e.hom (homToHom0 Y.polarization) =
      r • homToHom0 (WX.pullbackMap P b V X.polarization) := by
  let WX := X.dualWitness P
  let WQ := WX.pullback P q
  let WY := Y.dualWitness P
  let WYQ := WY.pullback P i.hom
  let eQ := rationalMarkChangeReduction b i hq e
  have hm : comp0 _ _ _ (mark[X] e).hom (j₀).hom = eQ.hom := by
    change (eQ.hom ≫ (j₀).inv) ≫ (j₀).hom = eQ.hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hz : homToHom0 (Z).polarization = W.rationalPullback P WYQ (j₀).hom
      (homToHom0 (YQ).polarization) := homToHom0_transportDvrGenericPolarization P YQ B₀ W j
  have hcomp := DualWitness.rationalPullback_comp (A := X₀) (B := B₀) (C := Y₀)
    P WQ W WYQ (mark[X] e).hom (j₀).hom (homToHom0 (YQ).polarization)
  have hp : WQ.rationalPullback P W (mark[X] e).hom (homToHom0 (Z).polarization) =
      WQ.rationalPullback P WYQ eQ.hom (homToHom0 (YQ).polarization) := by
    calc
      _ = WQ.rationalPullback P W (mark[X] e).hom
          (W.rationalPullback P WYQ (j₀).hom (homToHom0 (YQ).polarization)) :=
        congrArg (fun l : Hom0 B₀ (W.dual P) => WQ.rationalPullback P W (mark[X] e).hom l) hz
      _ = _ := hcomp.symm.trans (congrArg (fun f : Hom0 X₀ Y₀ =>
        WQ.rationalPullback P WYQ f (homToHom0 (YQ).polarization)) hm)
  refine Iff.trans ?_ (rationalMarkChangeReduction_multiple_iff P b naturality i hq WX V WY WQ WYQ
    X.polarization Y.polarization e r)
  exact ⟨fun h => hp.symm.trans h, fun h => hp.trans h⟩

end Langlands.Shimura.PEL.PolarizedWeilLevel
