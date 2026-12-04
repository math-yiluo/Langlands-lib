import Langlands.Cohomology.SemilinearQuasiEtaleSmoothPullbackComp
import Langlands.Cohomology.SemilinearQuasiEtaleConstantPullback

/-!
# Identity and composition laws for pullback maps with constant coefficients

For equivariant arrows `f : X ⟶ Y` and `g : Y ⟶ Z` of `SpaceOverField` satisfying
`QuasiEtaleTransfer`, the pullback maps `constantSmoothCohomologyPullback` on smooth cohomology
with constant coefficients satisfy

* `constantSmoothCohomologyPullback_comp`: the map along `f ≫ g` is the map along `g` followed
  by the map along `f`;
* `constantSmoothCohomologyPullback_id`: the map along `𝟙 X` is the identity.

The proofs combine `smoothCohomologyPullback_comp` and `smoothCohomologyPullback_id` with the
compatibility of the identifications `constantSheafPullbackIso` with `sheafPullbackCompIso` and
`sheafPullbackIdIso` (`constantSheafPullbackIso_inv_comp`, `constantSheafPullbackIso_inv_id`).
These are checked after the unit of sheafification, using
`toSheafify_constantSheafPullbackIso_inv_app_hom`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Analytic Langlands.Analytic.SpaceOverField
open Langlands.Sheaf.Equivariant Langlands.Sheaf.Equivariant.TwistedOver
open Langlands.Cohomology.SemilinearQuasiEtaleGlobalComparison
open Langlands.Cohomology.SemilinearQuasiEtaleSmoothPullback

universe u v z w

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Cohomology.SemilinearQuasiEtaleConstantPullback

variable (R : Type (max (u + 1) (v + 1) z w)) [CommRing R]

set_option hygiene false in
local notation "M" => ModuleCat.{max (u + 1) (v + 1) z w} R

private theorem twistedHasSheafify'' {G : Type z} [Group G] {W : SpaceOverField.{u, v}}
    (ρ : G →* Aut W) :
    HasSheafify (twistedTopology ρ (varyingFieldQuasiEtaleTopology W)) M :=
  haveI := essentiallySmallSelf.{w} (TwistedOver varyingFieldQuasiEtale ρ)
  hasSheafifyEssentiallySmallSite _ M

private theorem twistedHasWeakSheafify'' {G : Type z} [Group G] {W : SpaceOverField.{u, v}}
    (ρ : G →* Aut W) :
    HasWeakSheafify (twistedTopology ρ (varyingFieldQuasiEtaleTopology W)) M :=
  haveI := twistedHasSheafify''.{u, v, z, w} R ρ
  inferInstance

set_option hygiene false in
/-- The constant smooth sheaf functor on the twisted compact-probe site of an action `P`. -/
local notation "CS" P => @discreteConstantSheaf _ _ _ _ _ (semilinearCompactLiftSystem P)
  (twistedTopology P (varyingFieldQuasiEtaleTopology _)) R _
  (twistedHasWeakSheafify''.{u, v, z, w} R P) inferInstance

variable {G : Type z} [Group G] {X Y Z : SpaceOverField.{u, v}} {f : X ⟶ Y} {g : Y ⟶ Z}
  (hf : QuasiEtaleTransfer f) (hg : QuasiEtaleTransfer g)
  (ρX : G →* Aut X) (ρY : G →* Aut Y) (ρZ : G →* Aut Z)
  (hρf : ∀ t : G, (ρX t).asIso.hom ≫ f = f ≫ (ρY t).asIso.hom)
  (hρg : ∀ t : G, (ρY t).asIso.hom ≫ g = g ≫ (ρZ t).asIso.hom)
  (hρfg : ∀ t : G, (ρX t).asIso.hom ≫ (f ≫ g) = (f ≫ g) ≫ (ρZ t).asIso.hom)

/-- The identification of the pullback of a constant sheaf with the constant sheaf is
compatible with composition: along `f ≫ g`, followed by `sheafPullbackCompIso`, it is the
identification along `f` followed by the pullback along `f` of the identification along
`g`. -/
theorem constantSheafPullbackIso_inv_comp (N : M) :
    haveI := twistedHasSheafify''.{u, v, z, w} R ρX
    haveI := twistedHasSheafify''.{u, v, z, w} R ρY
    haveI := twistedHasSheafify''.{u, v, z, w} R ρZ
    (constantSheafPullbackIso.{u, v, z, w} R (hf.trans hg) ρX ρZ hρfg).inv.app N ≫
        (sheafPullbackCompIso.{u, v, z, w} R hf hg ρX ρY ρZ hρf hρg hρfg).hom.app
          ((constantSheaf (twistedTopology ρZ (varyingFieldQuasiEtaleTopology Z)) M).obj N) =
      (constantSheafPullbackIso.{u, v, z, w} R hf ρX ρY hρf).inv.app N ≫
        (sheafPullback.{u, v, z, w} R hf ρX ρY hρf).map
          ((constantSheafPullbackIso.{u, v, z, w} R hg ρY ρZ hρg).inv.app N) := by
  have := twistedHasSheafify''.{u, v, z, w} R ρX
  have := twistedHasSheafify''.{u, v, z, w} R ρY
  have := twistedHasSheafify''.{u, v, z, w} R ρZ
  apply ObjectProperty.hom_ext
  refine sheafify_hom_ext _ _ _ (((sheafPullback.{u, v, z, w} R hf ρX ρY hρf).obj
    ((sheafPullback.{u, v, z, w} R hg ρY ρZ hρg).obj
      ((constantSheaf (twistedTopology ρZ (varyingFieldQuasiEtaleTopology Z)) M).obj N))).property)
    ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    ← Category.assoc, ← Category.assoc,
    toSheafify_constantSheafPullbackIso_inv_app_hom, toSheafify_constantSheafPullbackIso_inv_app_hom]
  refine NatTrans.ext (funext fun U => ?_)
  have hg' := NatTrans.congr_app
    (toSheafify_constantSheafPullbackIso_inv_app_hom.{u, v, z, w} R hg ρY ρZ hρg N)
    (op ((twistedQuasiEtalePostcompose hf ρX ρY hρf).obj U.unop))
  have hnat := (toSheafify (twistedTopology ρZ (varyingFieldQuasiEtaleTopology Z))
    ((Functor.const _).obj N)).naturality
      (twistedQuasiEtalePostcomposeCompInv hf hg ρX ρY ρZ hρf hρg hρfg U.unop).op
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.op_obj,
    Functor.const_obj_map] at hg' hnat ⊢
  exact hnat.symm.trans hg'.symm

/-- The identification of the pullback of a constant sheaf along `𝟙 X` with the constant
sheaf, followed by `sheafPullbackIdIso`, is the identity. -/
theorem constantSheafPullbackIso_inv_id
    (hρid : ∀ t : G, (ρX t).asIso.hom ≫ 𝟙 X = 𝟙 X ≫ (ρX t).asIso.hom) (N : M) :
    haveI := twistedHasSheafify''.{u, v, z, w} R ρX
    (constantSheafPullbackIso.{u, v, z, w} R (QuasiEtaleTransfer.id X) ρX ρX hρid).inv.app N ≫
        (sheafPullbackIdIso.{u, v, z, w} R ρX hρid).hom.app
          ((constantSheaf (twistedTopology ρX (varyingFieldQuasiEtaleTopology X)) M).obj N) =
      𝟙 _ := by
  have := twistedHasSheafify''.{u, v, z, w} R ρX
  apply ObjectProperty.hom_ext
  refine sheafify_hom_ext _ _ _
    ((constantSheaf (twistedTopology ρX (varyingFieldQuasiEtaleTopology X)) M).obj N).property ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
    ← Category.assoc, toSheafify_constantSheafPullbackIso_inv_app_hom]
  refine NatTrans.ext (funext fun U => ?_)
  have hnat := (toSheafify (twistedTopology ρX (varyingFieldQuasiEtaleTopology X))
    ((Functor.const _).obj N)).naturality
      (twistedQuasiEtalePostcomposeIdInv ρX hρid U.unop).op
  simp only [NatTrans.comp_app, NatTrans.id_app, Functor.whiskerLeft_app, Functor.op_obj,
    Functor.const_obj_map] at hnat ⊢
  exact hnat.symm.trans (Category.id_comp _)

section Smooth

variable [TopologicalSpace G] [IsTopologicalGroup G]
  [refX : (semilinearCompactLiftSystem ρX).HasFiniteEquivariantRefinements
    (twistedTopology ρX (varyingFieldQuasiEtaleTopology X))]
  [refY : (semilinearCompactLiftSystem ρY).HasFiniteEquivariantRefinements
    (twistedTopology ρY (varyingFieldQuasiEtaleTopology Y))]
  [refZ : (semilinearCompactLiftSystem ρZ).HasFiniteEquivariantRefinements
    (twistedTopology ρZ (varyingFieldQuasiEtaleTopology Z))]

omit [IsTopologicalGroup G] in
include refX refY refZ in
/-- `constantSheafPullbackIso_inv_comp` for constant smooth sheaves, in the direction of the
isomorphisms `discreteConstantSheafPullbackIso`. -/
theorem discreteConstantSheafPullbackIso_hom_comp (N : M) :
    (gSheafPullbackCompIso.{u, v, z, w} R hf hg ρX ρY ρZ hρf hρg hρfg).inv.app ((CS ρZ).obj N) ≫
        (discreteConstantSheafPullbackIso.{u, v, z, w} R (hf.trans hg) ρX ρZ hρfg).hom.app N =
      (gSheafPullback.{u, v, z, w} R hf ρX ρY hρf).map
          ((discreteConstantSheafPullbackIso.{u, v, z, w} R hg ρY ρZ hρg).hom.app N) ≫
        (discreteConstantSheafPullbackIso.{u, v, z, w} R hf ρX ρY hρf).hom.app N := by
  have h : ((discreteConstantSheafPullbackIso.{u, v, z, w} R (hf.trans hg) ρX ρZ hρfg).app N).symm ≪≫
        (gSheafPullbackCompIso.{u, v, z, w} R hf hg ρX ρY ρZ hρf hρg hρfg).app ((CS ρZ).obj N) =
      ((discreteConstantSheafPullbackIso.{u, v, z, w} R hf ρX ρY hρf).app N).symm ≪≫
        ((gSheafPullback.{u, v, z, w} R hf ρX ρY hρf).mapIso
          ((discreteConstantSheafPullbackIso.{u, v, z, w} R hg ρY ρZ hρg).app N)).symm :=
    Iso.ext (by
      apply ((semilinearCompactLiftSystem ρX).discreteSheafInclusion M
        (twistedTopology ρX (varyingFieldQuasiEtaleTopology X))).map_injective
      have hpX : ∀ {A B} (x : ((semilinearCompactLiftSystem ρX).discreteSheafInclusion M
          (twistedTopology ρX (varyingFieldQuasiEtaleTopology X))).obj A ⟶
            ((semilinearCompactLiftSystem ρX).discreteSheafInclusion M
              (twistedTopology ρX (varyingFieldQuasiEtaleTopology X))).obj B),
          (((semilinearCompactLiftSystem ρX).discreteSheafInclusion M
            (twistedTopology ρX (varyingFieldQuasiEtaleTopology X))).preimage x).hom = x :=
        fun x => Functor.map_preimage _ x
      have hpY : ∀ {A B} (x : ((semilinearCompactLiftSystem ρY).discreteSheafInclusion M
          (twistedTopology ρY (varyingFieldQuasiEtaleTopology Y))).obj A ⟶
            ((semilinearCompactLiftSystem ρY).discreteSheafInclusion M
              (twistedTopology ρY (varyingFieldQuasiEtaleTopology Y))).obj B),
          (((semilinearCompactLiftSystem ρY).discreteSheafInclusion M
            (twistedTopology ρY (varyingFieldQuasiEtaleTopology Y))).preimage x).hom = x :=
        fun x => Functor.map_preimage _ x
      have hT : ∀ {A B} (y : A ⟶ B),
          ((gSheafPullback.{u, v, z, w} R hf ρX ρY hρf).map y).hom =
            (sheafPullback.{u, v, z, w} R hf ρX ρY hρf).map y.hom := fun _ => rfl
      simp [discreteConstantSheafPullbackIso, gSheafPullbackCompIso, hpX, hpY, hT]
      exact constantSheafPullbackIso_inv_comp.{u, v, z, w} R hf hg ρX ρY ρZ hρf hρg hρfg N)
  exact congrArg Iso.inv h

include refX refY refZ in
/-- Composition law for the pullback maps on smooth cohomology with constant coefficients: the
map along `f ≫ g` is the map along `g` followed by the map along `f`. -/
theorem constantSmoothCohomologyPullback_comp (q : ℕ) :
    constantSmoothCohomologyPullback.{u, v, z, w} R (hf.trans hg) ρX ρZ hρfg q =
      constantSmoothCohomologyPullback.{u, v, z, w} R hg ρY ρZ hρg q ≫
        constantSmoothCohomologyPullback.{u, v, z, w} R hf ρX ρY hρf q := by
  refine NatTrans.ext (funext fun N => ?_)
  have hc := NatTrans.congr_app
    (smoothCohomologyPullback_comp.{u, v, z, w} R hf hg ρX ρY ρZ hρf hρg hρfg q) ((CS ρZ).obj N)
  have hn := (smoothCohomologyPullback.{u, v, z, w} R hf ρX ρY hρf q).naturality
    ((discreteConstantSheafPullbackIso.{u, v, z, w} R hg ρY ρZ hρg).hom.app N)
  have hd := discreteConstantSheafPullbackIso_hom_comp.{u, v, z, w} R hf hg ρX ρY ρZ hρf hρg hρfg N
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.comp_obj, Functor.comp_map] at hc hn
  simp only [constantSmoothCohomologyPullback, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Category.assoc]
  rw [reassoc_of% hn, ← Functor.map_comp, ← hd, Functor.map_comp, ← reassoc_of% hc,
    ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]

section Identity

variable (hρid : ∀ t : G, (ρX t).asIso.hom ≫ 𝟙 X = 𝟙 X ≫ (ρX t).asIso.hom)

omit [IsTopologicalGroup G] in
include refX in
/-- Along `𝟙 X`, the identification of the pullback of a constant smooth sheaf with the
constant smooth sheaf is `gSheafPullbackIdIso`. -/
theorem discreteConstantSheafPullbackIso_hom_id (N : M) :
    (discreteConstantSheafPullbackIso.{u, v, z, w} R (QuasiEtaleTransfer.id X) ρX ρX hρid).hom.app
        N =
      (gSheafPullbackIdIso.{u, v, z, w} R ρX hρid).hom.app ((CS ρX).obj N) := by
  have hpX : ∀ {A B} (x : ((semilinearCompactLiftSystem ρX).discreteSheafInclusion M
      (twistedTopology ρX (varyingFieldQuasiEtaleTopology X))).obj A ⟶
        ((semilinearCompactLiftSystem ρX).discreteSheafInclusion M
          (twistedTopology ρX (varyingFieldQuasiEtaleTopology X))).obj B),
      (((semilinearCompactLiftSystem ρX).discreteSheafInclusion M
        (twistedTopology ρX (varyingFieldQuasiEtaleTopology X))).preimage x).hom = x :=
    fun x => Functor.map_preimage _ x
  have h : (discreteConstantSheafPullbackIso.{u, v, z, w} R (QuasiEtaleTransfer.id X) ρX ρX
        hρid).inv.app N ≫
      (gSheafPullbackIdIso.{u, v, z, w} R ρX hρid).hom.app ((CS ρX).obj N) = 𝟙 _ := by
    apply ((semilinearCompactLiftSystem ρX).discreteSheafInclusion M
      (twistedTopology ρX (varyingFieldQuasiEtaleTopology X))).map_injective
    simp [discreteConstantSheafPullbackIso, gSheafPullbackIdIso, hpX]
    exact constantSheafPullbackIso_inv_id.{u, v, z, w} R ρX hρid N
  calc _ = (discreteConstantSheafPullbackIso.{u, v, z, w} R (QuasiEtaleTransfer.id X) ρX ρX
        hρid).hom.app N ≫
        ((discreteConstantSheafPullbackIso.{u, v, z, w} R (QuasiEtaleTransfer.id X) ρX ρX
          hρid).inv.app N ≫
          (gSheafPullbackIdIso.{u, v, z, w} R ρX hρid).hom.app ((CS ρX).obj N)) := by
        rw [h, Category.comp_id]
    _ = _ := by rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]

include refX in
/-- Identity law for the pullback maps on smooth cohomology with constant coefficients: the
map along `𝟙 X` is the identity. -/
theorem constantSmoothCohomologyPullback_id (q : ℕ) :
    constantSmoothCohomologyPullback.{u, v, z, w} R (QuasiEtaleTransfer.id X) ρX ρX hρid q =
      𝟙 _ := by
  refine NatTrans.ext (funext fun N => ?_)
  have hc := NatTrans.congr_app
    (smoothCohomologyPullback_id.{u, v, z, w} R ρX hρid q) ((CS ρX).obj N)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_inv_app] at hc
  simp only [constantSmoothCohomologyPullback, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, NatTrans.id_app]
  rw [discreteConstantSheafPullbackIso_hom_id.{u, v, z, w} R ρX hρid N]
  exact hc

end Identity

end Smooth

end Langlands.Cohomology.SemilinearQuasiEtaleConstantPullback
