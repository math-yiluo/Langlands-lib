import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalDualWitnessPullback
import Langlands.AbelianScheme.PolarizedFiniteLevel.IntegralLiftChangeOfReduction
import Langlands.AbelianScheme.BaseChangeSurjectiveRigidity

/-! # Rational markings under a change of reduction presentation -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

variable {S T Q : Scheme.{u}} [QuasiSeparatedSpace S] [QuasiSeparatedSpace T] [QuasiSeparatedSpace Q]
  (P : Prerequisites.{u})

/-- The pullback of a dual-valued rational map by a rational isomorphism is injective. -/
theorem DualWitness.rationalPullback_injective {X Y : AbelianScheme S}
    (U : DualWitness X) (V : DualWitness Y)
    (e : Rationalization.of X ≅ Rationalization.of Y) :
    Function.Injective (U.rationalPullback P V e.hom) := by
  intro l m h
  have he := congrArg (V.rationalPullback P U e.inv) h
  rw [← DualWitness.rationalPullback_comp, ← DualWitness.rationalPullback_comp,
    show comp0 Y X Y e.inv e.hom = id0 Y from e.inv_hom_id,
    DualWitness.rationalPullback_id, DualWitness.rationalPullback_id] at he
  exact he

variable (b : T ⟶ S)
  (naturality : DualAbelianBaseChangeNaturalityStatement.{u})

include naturality in
/-- A rational polarization multiple can be tested after a surjective
base change, with arbitrary dual witnesses for both pulled-back schemes. -/
theorem DualWitness.rationalPullback_multiple_iff [Surjective b]
    {X Y : AbelianScheme S} (U : DualWitness X) (V : DualWitness Y)
    (U' : DualWitness ((baseChange b).obj X)) (V' : DualWitness ((baseChange b).obj Y))
    (l : X ⟶ U.dual P) (m : Y ⟶ V.dual P) (f : Hom0 X Y) (r : ℚ) :
    U'.rationalPullback P V' (rationalBaseChangeHom b f) (homToHom0 (V.pullbackMap P b V' m)) =
        r • homToHom0 (U.pullbackMap P b U' l) ↔
      U.rationalPullback P V f (homToHom0 m) = r • homToHom0 l := by
  let E := (rationalization T).mapIso (U.baseChangeIso P b U')
  have he : comp0 _ _ _ (rationalBaseChangeHom b (r • homToHom0 l)) E.hom =
      r • homToHom0 (U.pullbackMap P b U' l) := by
    change comp0 _ _ _ (rationalBaseChangeHom b (r • homToHom0 l))
      (homToHom0 (U.baseChangeIso P b U').hom) = _
    rw [map_smul, map_smul, LinearMap.smul_apply]
    change r • comp0 _ _ _ (rationalBaseChangeHom b (Rationalization.ofHom l))
      (homToHom0 (U.baseChangeIso P b U').hom) = _
    rw [rationalBaseChangeHom_ofHom b l]
    exact congrArg (r • ·) (comp0_homToHom0 ((baseChange b).map l) (U.baseChangeIso P b U').hom)
  rw [← U.rationalPullback_baseChange P V b U' V' naturality f m, ← he]
  change (rationalBaseChange b).map (U.rationalPullback P V f (homToHom0 m)) ≫ E.hom =
      (rationalBaseChange b).map (r • homToHom0 l) ≫ E.hom ↔ _
  exact (cancel_mono E.hom).trans
    (rationalBaseChangeIsFaithful_of_surjective b X (U.dual P)).eq_iff

variable (i : Q ≅ T)

/-- Rational base change by an isomorphism of bases is an equivalence. -/
def rationalBaseChangeEquivalence : RationalCategory T ≌ RationalCategory Q :=
  CategoryTheory.Equivalence.mk (rationalBaseChange i.hom) (rationalBaseChange i.inv)
    (((rationalBaseChangeCompNatIso i.hom i.inv).symm ≪≫
      eqToIso (congrArg rationalBaseChange i.inv_hom_id) ≪≫ rationalBaseChangeIdNatIso).symm)
    ((rationalBaseChangeCompNatIso i.inv i.hom).symm ≪≫
      eqToIso (congrArg rationalBaseChange i.hom_inv_id) ≪≫ rationalBaseChangeIdNatIso)

variable {q : Q ⟶ S} (hq : i.hom ≫ b = q)

/-- The actual comparison between the two reductions of an abelian scheme. -/
def changeReductionIso (X : AbelianScheme S) :
    (baseChange q).obj X ≅ (baseChange i.hom).obj ((baseChange b).obj X) :=
  (eqToIso (congrArg baseChange hq.symm) ≪≫ baseChangeCompNatIso b i.hom).app X

omit [QuasiSeparatedSpace S] [QuasiSeparatedSpace T] [QuasiSeparatedSpace Q] in
theorem changeReductionIso_comp {X Y : AbelianScheme S} (f : Hom0 X Y) :
    comp0 _ _ _ (rationalBaseChangeHom q f) (homToHom0 (changeReductionIso b i hq Y).hom) =
      comp0 _ _ _ (homToHom0 (changeReductionIso b i hq X).hom)
        (rationalBaseChangeHom i.hom (rationalBaseChangeHom b f)) := by
  subst q
  simpa only [changeReductionIso, NatIso.trans_app, eqToIso_refl, Iso.refl_trans,
    baseChangeCompNatIso, NatIso.ofComponents.app]
    using rationalBaseChangeHom_base_comp b i.hom f

/-- A rational marking transferred to the quotient presentation of the reduction. -/
def rationalMarkChangeReduction {X : AbelianScheme S} {Y : AbelianScheme T}
    (e : Rationalization.of ((baseChange b).obj X) ≅ Rationalization.of Y) :
    Rationalization.of ((baseChange q).obj X) ≅ Rationalization.of ((baseChange i.hom).obj Y) :=
  (rationalization Q).mapIso (changeReductionIso b i hq X) ≪≫ (rationalBaseChange i.hom).mapIso e

/-- The transport of rational markings between two presentations is bijective. -/
def rationalMarkChangeReductionEquiv (X : AbelianScheme S) (Y : AbelianScheme T) :
    (Rationalization.of ((baseChange b).obj X) ≅ Rationalization.of Y) ≃
      (Rationalization.of ((baseChange q).obj X) ≅ Rationalization.of ((baseChange i.hom).obj Y)) := by
  let G := rationalBaseChange i.hom
  let E := rationalBaseChangeEquivalence i
  let : G.IsEquivalence := inferInstanceAs E.functor.IsEquivalence
  let c := (rationalization Q).mapIso (changeReductionIso b i hq X)
  refine { toFun := rationalMarkChangeReduction b i hq
           invFun := fun e => G.preimageIso (c.symm ≪≫ e)
           left_inv := ?_, right_inv := ?_ }
  · intro e
    apply Iso.ext
    apply G.map_injective
    change G.map (G.preimage (c.inv ≫ c.hom ≫ G.map e.hom)) = _
    rw [G.map_preimage, c.inv_hom_id_assoc]
  · intro e
    apply Iso.ext
    change c.hom ≫ G.map (G.preimage (c.inv ≫ e.hom)) = _
    rw [G.map_preimage, c.hom_inv_id_assoc]

/-- Equivariance of a reduced marking is the same in the two presentations. -/
theorem rationalMarkChangeReduction_intertwines_iff {X : AbelianScheme S} {Y : AbelianScheme T}
    (e : Rationalization.of ((baseChange b).obj X) ≅ Rationalization.of Y)
    (f : Hom0 X X) (g : Hom0 Y Y) :
    comp0 _ _ _ (rationalBaseChangeHom q f) (rationalMarkChangeReduction b i hq e).hom =
      comp0 _ _ _ (rationalMarkChangeReduction b i hq e).hom (rationalBaseChangeHom i.hom g) ↔
    comp0 _ _ _ (rationalBaseChangeHom b f) e.hom = comp0 _ _ _ e.hom g := by
  let c := (rationalization Q).mapIso (changeReductionIso b i hq X)
  let G := rationalBaseChange i.hom
  let : Surjective i.hom := inferInstance
  have h : (rationalBaseChange q).map f ≫ c.hom = c.hom ≫ G.map ((rationalBaseChange b).map f) :=
    changeReductionIso_comp b i hq f
  change (rationalBaseChange q).map f ≫ c.hom ≫ G.map e.hom =
    (c.hom ≫ G.map e.hom) ≫ G.map g ↔ _
  rw [← Category.assoc, h, Category.assoc, Category.assoc, ← G.map_comp, ← G.map_comp, cancel_epi]
  exact (rationalBaseChangeIsFaithful_of_surjective i.hom ((baseChange b).obj X) Y).eq_iff

set_option maxHeartbeats 5600000 in
/-- Comparison of a map between two marked reductions is independent of
the chosen presentation of the reduction base. -/
theorem rationalMarkChangeReduction_comp_iff {X X' : AbelianScheme S} {Y : AbelianScheme T}
    (e : Rationalization.of ((baseChange b).obj X) ≅ Rationalization.of Y)
    (e' : Rationalization.of ((baseChange b).obj X') ≅ Rationalization.of Y)
    (f : Rationalization.of X ≅ Rationalization.of X') :
    rationalBaseChangeIso q f ≪≫ rationalMarkChangeReduction b i hq e' =
      rationalMarkChangeReduction b i hq e ↔ rationalBaseChangeIso b f ≪≫ e' = e := by
  let G := rationalBaseChange i.hom
  let c := (rationalization Q).mapIso (changeReductionIso b i hq X)
  let c' := (rationalization Q).mapIso (changeReductionIso b i hq X')
  let : Surjective i.hom := inferInstance
  let F := rationalBaseChange q
  let F₀ := rationalBaseChange b
  have h : F.map f.hom ≫ c'.hom = c.hom ≫ G.map (F₀.map f.hom) :=
    changeReductionIso_comp b i hq (X := X) (Y := X') f.hom
  have he : (rationalBaseChangeIso q f ≪≫ rationalMarkChangeReduction b i hq e').hom =
      c.hom ≫ G.map ((rationalBaseChangeIso b f ≪≫ e').hom) := by
    change F.map f.hom ≫ c'.hom ≫ G.map e'.hom = c.hom ≫ G.map (F₀.map f.hom ≫ e'.hom)
    rw [← Category.assoc, h, Category.assoc, G.map_comp]
  simp only [Iso.ext_iff, he]
  change c.hom ≫ G.map ((rationalBaseChangeIso b f ≪≫ e').hom) =
    c.hom ≫ G.map e.hom ↔ _
  rw [cancel_epi]
  let l : Hom0 ((baseChange b).obj X) Y := (rationalBaseChangeIso b f ≪≫ e').hom
  let r : Hom0 ((baseChange b).obj X) Y := e.hom
  change rationalBaseChangeHom i.hom l = rationalBaseChangeHom i.hom r ↔ l = r
  exact (rationalBaseChangeIsFaithful_of_surjective i.hom ((baseChange b).obj X) Y).eq_iff

include naturality in
/-- Transferring a marking to the quotient preserves and reflects its actual
polarization multiplier. -/
theorem rationalMarkChangeReduction_multiple_iff {X : AbelianScheme S} {Y : AbelianScheme T}
    (U : DualWitness X) (V : DualWitness ((baseChange b).obj X)) (W : DualWitness Y)
    (UQ : DualWitness ((baseChange q).obj X)) (WQ : DualWitness ((baseChange i.hom).obj Y))
    (l : X ⟶ U.dual P) (m : Y ⟶ W.dual P)
    (e : Rationalization.of ((baseChange b).obj X) ≅ Rationalization.of Y) (r : ℚ) :
    UQ.rationalPullback P WQ (rationalMarkChangeReduction b i hq e).hom
        (homToHom0 (W.pullbackMap P i.hom WQ m)) =
      r • homToHom0 (U.pullbackMap P q UQ l) ↔
    V.rationalPullback P W e.hom (homToHom0 m) = r • homToHom0 (U.pullbackMap P b V l) := by
  subst q
  let VQ := V.pullback P i.hom
  let c := baseChangeCompIso b i.hom X
  let cQ := (rationalization Q).mapIso c
  let Xq : AbelianScheme Q := (baseChange (i.hom ≫ b)).obj X
  let Xr : AbelianScheme Q := (baseChange i.hom).obj ((baseChange b).obj X)
  let Yr : AbelianScheme Q := (baseChange i.hom).obj Y
  let f : Hom0 Xq Xr := homToHom0 c.hom
  let g : Hom0 Xr Yr := rationalBaseChangeHom i.hom e.hom
  let l' : Xr ⟶ VQ.dual P := V.pullbackMap P i.hom VQ (U.pullbackMap P b V l)
  let m' : Yr ⟶ WQ.dual P := W.pullbackMap P i.hom WQ m
  have hm : (rationalMarkChangeReduction b i rfl e).hom =
      comp0 Xq Xr Yr f g := by
    change comp0 Xq Xr Yr (homToHom0 ((changeReductionIso b i rfl X).hom)) g = _
    have he : (changeReductionIso b i rfl X).hom = c.hom := by
      simp [changeReductionIso, baseChangeCompNatIso, c]
    rw [he]
  have hcomp := DualWitness.rationalPullback_comp (A := Xq) (B := Xr) (C := Yr)
    P UQ VQ WQ f g (homToHom0 m')
  have hl : homToHom0 (U.pullbackMap P (i.hom ≫ b) UQ l) =
      UQ.rationalPullback P VQ f (homToHom0 l') := by
    rw [U.pullbackMap_comp P b i.hom V UQ VQ l]
    exact (DualWitness.rationalPullback_ofHom P UQ VQ c l').symm
  have hs := DualWitness.rationalPullback_smul P UQ VQ f r (homToHom0 l')
  change UQ.rationalPullback P WQ (rationalMarkChangeReduction b i rfl e).hom (homToHom0 m') =
    r • homToHom0 (U.pullbackMap P (i.hom ≫ b) UQ l) ↔ _
  rw [hm, hcomp, hl, ← hs]
  let : Surjective i.hom := inferInstance
  exact ((UQ.rationalPullback_injective P VQ cQ).eq_iff).trans
    (DualWitness.rationalPullback_multiple_iff P i.hom naturality V W VQ WQ _ _ e.hom r)

end Langlands.AbelianScheme.PolarizedFiniteLevel
