import Mathlib.Topology.Sheaves.Module
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherenceClosure
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InternalHomSiteEquivalence

/-! # Coherent modules on open subspaces -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open _root_.SheafOfModules (free mapFreeIso unit)
open Stacks.SheafOfModules

namespace Langlands.Cohomology

universe u

variable {X : TopCat.{u}}

private abbrev opensTopology (X : Type u) [TopologicalSpace X] := Opens.grothendieckTopology X

private abbrev imageOpen (G : Opens X) (V : Opens G) :=
  (G.overEquivalence.inverse.obj V).left

private abbrev openSliceEquivalence (G : Opens X) (V : Opens G) :
    Over V ≌ Over (imageOpen G V) :=
  (Over.postEquiv (X := V) G.overEquivalence.symm).trans
    (Over.iteratedSliceEquiv (G.overEquivalence.inverse.obj V))

private instance (G : Opens X) :
    G.overEquivalence.symm.functor.IsContinuous (opensTopology G) ((opensTopology X).over G) :=
  inferInstanceAs (G.overEquivalence.inverse.IsContinuous _ _)

private instance (G : Opens X) :
    G.overEquivalence.symm.inverse.IsContinuous ((opensTopology X).over G) (opensTopology G) :=
  inferInstanceAs (G.overEquivalence.functor.IsContinuous _ _)

set_option backward.isDefEq.respectTransparency false in
private instance (G : Opens X) (V : Opens G) :
    (openSliceEquivalence G V).functor.IsContinuous
      ((opensTopology G).over V) ((opensTopology X).over (imageOpen G V)) := by
  have h := Over.postEquivFunctorIsContinuous (J := opensTopology G)
    (K := (opensTopology X).over G) G.overEquivalence.symm V
  exact @Functor.isContinuous_comp _ _ _ _ _ _ _ _ _ (((opensTopology X).over G).over
    (G.overEquivalence.inverse.obj V)) _ h inferInstance

set_option backward.isDefEq.respectTransparency false in
private instance (G : Opens X) (V : Opens G) :
    (openSliceEquivalence G V).inverse.IsContinuous
      ((opensTopology X).over (imageOpen G V)) ((opensTopology G).over V) := by
  have h := Over.postEquivInverseIsContinuous (J := opensTopology G)
    (K := (opensTopology X).over G) G.overEquivalence.symm V
  exact @Functor.isContinuous_comp _ _ _ _ _ _ _ _ _ (((opensTopology X).over G).over
    (G.overEquivalence.inverse.obj V)) _ inferInstance h

private instance (G : Opens X) (V : Opens G) :
    (openSliceEquivalence G V).functor.IsCocontinuous
      ((opensTopology G).over V) ((opensTopology X).over (imageOpen G V)) :=
  ((openSliceEquivalence G V).toAdjunction.isCocontinuous_iff_coverPreserving _ _).mpr
    (CoverPreserving.of_isContinuous _ _ _)

private instance (G : Opens X) (V : Opens G) :
    (openSliceEquivalence G V).inverse.IsCocontinuous
      ((opensTopology X).over (imageOpen G V)) ((opensTopology G).over V) := by
  have h := CoverPreserving.of_isContinuous (openSliceEquivalence G V).functor
    ((opensTopology G).over V) ((opensTopology X).over (imageOpen G V))
  exact ((openSliceEquivalence G V).symm.toAdjunction.isCocontinuous_iff_coverPreserving _ _).mpr h

variable (R : Sheaf (opensTopology X) RingCat.{u})

private abbrev sliceRing (G : Opens X) (V : Opens G) :=
  (G.sheafRestrict.obj R).over V

private abbrev baseSliceRing (G : Opens X) (V : Opens G) :=
  R.over (imageOpen G V)

private def openSliceRingIso (G : Opens X) (V : Opens G) :
    baseSliceRing R G V ≅
      ((openSliceEquivalence G V).inverse.sheafPushforwardContinuous RingCat.{u}
        ((opensTopology X).over (imageOpen G V)) ((opensTopology G).over V)).obj
          (sliceRing R G V) :=
  ObjectProperty.isoMk _ (Functor.isoWhiskerRight (NatIso.op (openSliceEquivalence G V).counitIso)
    (baseSliceRing R G V).obj)

set_option backward.isDefEq.respectTransparency false in
private def openSliceModuleEquivalence (G : Opens X) (V : Opens G) :
    SheafOfModules.{u} (baseSliceRing R G V) ≌ SheafOfModules.{u} (sliceRing R G V) := by
  let e := openSliceEquivalence G V
  refine SheafOfModules.pushforwardPushforwardEquivalence e (𝟙 (sliceRing R G V))
    (openSliceRingIso R G V).hom ?_ ?_
  · ext T : 2
    change (baseSliceRing R G V).obj.map (e.counit.app T.unop).op =
      (baseSliceRing R G V).obj.map (e.counit.app T.unop).op ≫ 𝟙 _
    simp
  · ext T : 2
    change 𝟙 _ ≫ (baseSliceRing R G V).obj.map (e.counit.app (e.functor.obj T.unop)).op ≫
      (baseSliceRing R G V).obj.map (e.functor.map (e.unit.app T.unop)).op = 𝟙 _
    rw [Category.id_comp, ← Functor.map_comp, ← op_comp, e.functor_unit_comp T.unop]
    exact (baseSliceRing R G V).obj.map_id _

private theorem isFiniteType_openRestriction (G : Opens X)
    {N : SheafOfModules.{u} (R.over G)} [N.IsFiniteType] :
    ((G.sheafOfModulesEquivOver R).functor.obj N).IsFiniteType :=
  @isFiniteType_pushforward _ _ _ _ _ _ (R.over G) (G.sheafRestrict.obj R) _ _ _ _ _ _
    G.overEquivalence.inverse _ _ _ _ (𝟙 _) (Iso.refl _).isIso_hom
    (G.sheafOfModulesEquivOverUnit R) N _

private theorem isFiniteType_openSlice_forward (G : Opens X) (V : Opens G)
    {N : SheafOfModules.{u} (baseSliceRing R G V)} [N.IsFiniteType] :
    ((openSliceModuleEquivalence R G V).functor.obj N).IsFiniteType :=
  @isFiniteType_pushforward _ _ _ _ _ _ (baseSliceRing R G V) (sliceRing R G V) _ _ _ _ _ _
    (openSliceEquivalence G V).functor _ _ _ _ (𝟙 _) (Iso.refl _).isIso_hom (Iso.refl _) N _

private theorem isFiniteType_openSlice_inverse (G : Opens X) (V : Opens G)
    {N : SheafOfModules.{u} (sliceRing R G V)} [N.IsFiniteType] :
    ((openSliceModuleEquivalence R G V).inverse.obj N).IsFiniteType := by
  let E := openSliceModuleEquivalence R G V
  have hUnit : E.inverse.obj (unit (sliceRing R G V)) ≅ unit (baseSliceRing R G V) :=
    (E.unitIso.app (unit (baseSliceRing R G V))).symm
  exact isFiniteType_pushforward (G := (openSliceEquivalence G V).inverse)
    (openSliceRingIso R G V).hom hUnit

set_option maxHeartbeats 600000 in
/-- The restriction of a coherent module to the space of an open subspace is coherent. -/
theorem isCoherent_openRestriction (M : SheafOfModules.{u} R) [IsCoherent M] (G : Opens X) :
    IsCoherent ((G.sheafOfModulesEquivOver R).functor.obj (M.over G)) := by
  have hM : (M.over G).IsFiniteType := isFiniteType_over_of_isFiniteType G
  refine ⟨isFiniteType_openRestriction R G, fun V I hI φ => ?_⟩
  let W := imageOpen G V
  let E : SheafOfModules.{u} (R.over W) ≌ SheafOfModules.{u} (sliceRing R G V) :=
    openSliceModuleEquivalence R G V
  let P := free (R := sliceRing R G V) I
  have hP : P.IsFiniteType := isFiniteType_free I
  have hN : (E.inverse.obj P).IsFiniteType :=
    isFiniteType_openSlice_inverse R G V (N := P)
  let f : P ⟶ E.functor.obj (M.over W) := φ
  let g : E.inverse.obj P ⟶ M.over W := E.inverse.map f ≫ (E.unitIso.app (M.over W)).inv
  have hK : (kernel g).IsFiniteType := isFiniteType_kernel_over_of_isCoherent W g
  have hK' : (E.inverse.obj (kernel f)).IsFiniteType := isFiniteType_of_iso.{u}
    (kernel.mapIso g (E.inverse.map f) (Iso.refl _) (E.unitIso.app (M.over W)) (by simp [g]) ≪≫
      (PreservesKernel.iso E.inverse f).symm)
  have : ((E.inverse ⋙ E.functor).obj (kernel f)).IsFiniteType :=
    isFiniteType_openSlice_forward R G V (N := E.inverse.obj (kernel f))
  exact isFiniteType_of_iso.{u} (E.counitIso.app (kernel f))

set_option backward.isDefEq.respectTransparency false in
/-- The relation module of a finite row in a coherent module is coherent on the
open supporting the row if the structure ring is coherent. -/
theorem isCoherent_open_free_kernel (M : SheafOfModules.{u} R) [IsCoherent M]
    [IsCoherent (unit.{u} R)] (G : Opens X) {I : Type u} [Finite I]
    (f : free (R := R.over G) I ⟶ M.over G) :
    IsCoherent ((G.sheafOfModulesEquivOver R).functor.obj (kernel f)) := by
  let E := G.sheafOfModulesEquivOver R
  have hM : IsCoherent (E.functor.obj (M.over G)) := isCoherent_openRestriction R M G
  have hO : IsCoherent (unit.{u} (G.sheafRestrict.obj R)) :=
    isCoherent_openRestriction R (unit R) G
  have hfree : IsCoherent (free (R := G.sheafRestrict.obj R) I) :=
    isCoherent_sigma (fun _ : I => unit (G.sheafRestrict.obj R)) (fun _ => hO)
  have hEfree : IsCoherent (E.functor.obj (free (R := R.over G) I)) :=
    (coherentModules _).prop_of_iso
      (mapFreeIso E.functor I (G.sheafOfModulesEquivOverUnit R).symm) hfree
  exact (coherentModules _).prop_of_iso (PreservesKernel.iso E.functor f).symm
    (isCoherent_kernel (E.functor.map f))

end Langlands.Cohomology
