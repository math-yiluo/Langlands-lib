import Langlands.Geometry.ProEtaleGaloisActionUnitTransport
import Langlands.Geometry.ProEtaleGaloisTrace
import WeilConjectures.SixFunctors.NearbyCycles.BoundedConstructibleUnitIdentity
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleAdditive

/-!
# Trace followed by pullback for a finite étale Galois covering

The Galois norm on the derived direct image gives the sum of compactly supported pullbacks
once the action on bounded constructible complexes is expressed by unit transport.
-/

universe u

set_option autoImplicit false

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open scoped BigOperators

/-- Under the proper and compact-support composition isomorphisms, transporting the unit for
`s` through the direct image of `g` gives compactly supported pullback along `s`. -/
private theorem compactPullback_unitTransport_aux
    {DX DY DZ S : Type*} [Category DX] [Category DY] [Category DZ] [Category S]
    {Ug : DX ⥤ DY} {Us : DY ⥤ DZ} {Usg : DX ⥤ DZ}
    {Rg : DY ⥤ DX} {Rs : DZ ⥤ DY} {Rsg : DZ ⥤ DX}
    {Sg : DY ⥤ DX} {Ss : DZ ⥤ DY} {Ssg : DZ ⥤ DX}
    {AX : DX ⥤ S} {AY : DY ⥤ S} {AZ : DZ ⥤ S}
    (adj : Us ⊣ Rs) (ig : Sg ≅ Rg) (is : Ss ≅ Rs) (isg : Ssg ≅ Rsg)
    (uc : Usg ≅ Ug ⋙ Us) (lc : Rs ⋙ Rg ≅ Rsg) (sc : Ssg ≅ Ss ⋙ Sg)
    (cg : Sg ⋙ AX ≅ AY) (cs : Ss ⋙ AY ≅ AZ) (csg : Ssg ⋙ AX ≅ AZ)
    (hL : ∀ P, sc.hom.app P ≫ ig.hom.app (Ss.obj P) ≫ Rg.map (is.hom.app P) =
      isg.hom.app P ≫ lc.inv.app P)
    (hA : ∀ P, csg.inv.app P ≫ AX.map (sc.hom.app P) =
      cs.inv.app P ≫ cg.inv.app (Ss.obj P))
    (M : DX) :
    cg.inv.app (Ug.obj M) ≫ AX.map (ig.hom.app _) ≫
        AX.map (Rg.map (adj.unit.app (Ug.obj M)) ≫ lc.hom.app _ ≫ Rsg.map (uc.inv.app M)) ≫
        AX.map (isg.inv.app _) ≫ csg.hom.app _ =
      AY.map (adj.unit.app (Ug.obj M)) ≫ AY.map (is.inv.app _) ≫ cs.hom.app _ ≫
        AZ.map (uc.inv.app M) := by
  have hProper (P : DZ) :
      ig.hom.app (Rs.obj P) ≫ lc.hom.app P ≫ isg.inv.app P =
        Sg.map (is.inv.app P) ≫ sc.inv.app P := by
    apply (cancel_epi (sc.hom.app P ≫ Sg.map (is.hom.app P))).1
    simp only [Category.assoc]
    rw [ig.hom.naturality_assoc, reassoc_of% (hL P), Iso.inv_hom_id_app_assoc,
      Iso.hom_inv_id_app, ← Sg.map_comp_assoc, Iso.hom_inv_id_app, Sg.map_id,
      Category.id_comp, Iso.hom_inv_id_app]
  have hPoint (P : DZ) :
      cg.inv.app (Ss.obj P) ≫ AX.map (sc.inv.app P) ≫ csg.hom.app P = cs.hom.app P := by
    apply (cancel_epi (cs.inv.app P)).1
    rw [← Category.assoc, ← hA P, Category.assoc, ← AX.map_comp_assoc,
      Iso.hom_inv_id_app, AX.map_id, Category.id_comp, Iso.inv_hom_id_app, Iso.inv_hom_id_app]
  have hUnit :
      cg.inv.app (Ug.obj M) ≫ AX.map (ig.hom.app _) ≫
          AX.map (Rg.map (adj.unit.app (Ug.obj M))) =
        AY.map (adj.unit.app (Ug.obj M)) ≫ cg.inv.app _ ≫ AX.map (ig.hom.app _) := by
    have hn := cg.inv.naturality (adj.unit.app (Ug.obj M))
    dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at hn ⊢
    rw [← AX.map_comp, ← ig.hom.naturality, AX.map_comp, ← Category.assoc, ← hn,
      Category.assoc]
  have hCoeff :
      AX.map (Rsg.map (uc.inv.app M)) ≫ AX.map (isg.inv.app _) ≫ csg.hom.app _ =
        AX.map (isg.inv.app _) ≫ csg.hom.app _ ≫ AZ.map (uc.inv.app M) := by
    have hn := csg.hom.naturality (uc.inv.app M)
    dsimp only [Functor.comp_map] at hn
    rw [← AX.map_comp_assoc, isg.inv.naturality, AX.map_comp, Category.assoc, hn]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hUnit, hCoeff, ← AX.map_comp_assoc, ← AX.map_comp_assoc]
  simp only [Category.assoc, Functor.comp_obj]
  rw [hProper, AX.map_comp, Category.assoc]
  have hn := cg.inv.naturality (is.inv.app (Us.obj (Ug.obj M)))
  dsimp only [Functor.comp_map] at hn
  rw [← reassoc_of% hn, reassoc_of% (hPoint _)]

private theorem isProper_overEndOfComp {k : Type u} [Field k] {X Y : Over (Spec (.of k))}
    (g : Y ⟶ X) [IsFinite g.left] (s : Y.left ⟶ Y.left)
    (hs : s ≫ g.left = g.left) : IsProper (overEndOfComp g s hs).left := by
  change IsProper s
  have : IsFinite (s ≫ g.left) := hs.symm ▸ inferInstanceAs (IsFinite g.left)
  have : IsFinite s := IsFinite.of_comp s g.left
  infer_instance

private theorem map_norm {C E Γ : Type*} [Category C] [Category E] [Fintype Γ]
    [Preadditive C] [Preadditive E] (F : C ⥤ E) [F.Additive]
    {L M R : C} {P Q : E} (i : P ⟶ F.obj L) (j : F.obj R ⟶ Q)
    (trace : L ⟶ M) (unit : M ⟶ R) (action : Γ → (L ⟶ R)) (pullback : Γ → (P ⟶ Q))
    (t : P ⟶ F.obj M) (p : F.obj M ⟶ Q)
    (ht : t = i ≫ F.map trace) (hu : p = F.map unit ≫ j)
    (hn : trace ≫ unit = ∑ a, action a)
    (hp : ∀ a, i ≫ F.map (action a) ≫ j = pullback a) :
    t ≫ p = ∑ a, pullback a := by
  rw [ht, hu, Category.assoc, ← F.map_comp_assoc, hn, F.map_sum, Preadditive.sum_comp,
    Preadditive.comp_sum]
  exact Finset.sum_congr rfl (fun a _ ↦ hp a)

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

variable {X Y Z : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]

private theorem compactPullback_unitTransport (g : Y ⟶ X) (s : Z ⟶ Y)
    {h : Z ⟶ X} (hs : s ≫ g = h) [IsProper g.left] [IsProper s.left] [IsProper h.left]
    (M : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    (boundedConstructibleLowerShriekCompToPoint ℓ g).inv.app _ ≫
        (boundedConstructibleLowerShriek ℓ (toPoint X)).map
          ((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ g).hom.app _) ≫
        (boundedConstructibleLowerShriek ℓ (toPoint X)).map
          ((boundedConstructibleUnitTransport ℓ g s hs).app M) ≫
        (boundedConstructibleLowerShriek ℓ (toPoint X)).map
          ((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ h).inv.app _) ≫
        (boundedConstructibleLowerShriekCompToPoint ℓ h).hom.app _ =
      (compactPullback ℓ s).app
          ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj M) ≫
        (boundedConstructibleLowerShriek ℓ (toPoint Z)).map
          ((boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ s g).inv.app M ≫
            eqToHom (by rw [hs])) := by
  subst h
  rw [compactPullback_app]
  simp only [boundedConstructibleUnitTransport, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, eqToHom_refl, Category.comp_id, Category.assoc]
  exact compactPullback_unitTransport_aux
    (boundedConstructibleUpperStarLowerStarAdjunction ℓ s)
    (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ g)
    (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ s)
    (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ (s ≫ g))
    (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ s g)
    (boundedConstructibleLowerStarComp ℓ s g)
    (boundedConstructibleLowerShriekComp_padicAlgCl ℓ s g)
    (boundedConstructibleLowerShriekCompToPoint ℓ g)
    (boundedConstructibleLowerShriekCompToPoint ℓ s)
    (boundedConstructibleLowerShriekCompToPoint ℓ (s ≫ g))
    (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl_comp ℓ s g)
    (boundedConstructibleLowerShriekCompToPoint_assoc ℓ s g) M

private theorem boundedConstructibleGaloisTrace_comp_unit (g : Y ⟶ X) [IsFinite g.left]
    [Etale g.left] [Surjective g.left] {Γ : Type u} [Group Γ] [Fintype Γ]
    {ρ : Γ → (Y.left ⟶ Y.left)} (hρ : ∀ a, ρ a ≫ g.left = g.left)
    (hmul : ∀ a b, ρ a ≫ ρ b = ρ (a * b)) (hgal : ProEtale.IsGaloisAction g.left ρ)
    (M : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    (boundedConstructibleGaloisTrace ℓ g hρ hmul hgal).app M ≫
        (boundedConstructibleUpperStarLowerStarAdjunction ℓ g).unit.app M =
      ∑ a, (boundedConstructibleGaloisAction ℓ g hρ a).app M := by
  classical
  let F := (ProEtale.boundedConstructible (ProEtale.condensedRingObj
    (Profinite.padicAlgClRingObj ℓ) X.left)).ι
  apply F.map_injective
  change F.map (_ ≫ _) = F.map (∑ a, (boundedConstructibleGaloisAction ℓ g hρ a).app M)
  rw [F.map_comp, F.map_sum]
  simpa only [F, ObjectProperty.ι_map, NatTrans.comp_app, NatTrans.app_sum,
    boundedConstructibleGaloisTrace_app_hom,
    boundedConstructibleUpperStarLowerStarAdjunction_unit_app_hom,
    boundedConstructibleGaloisAction_app_hom] using!
    NatTrans.congr_app
      (derivedGaloisTrace_comp_derivedUnit (Profinite.padicAlgClRingObj ℓ) g.left hρ hmul hgal)
      M.obj

/-- Pullback along an endomorphism over `g`, on compactly supported cohomology with coefficients
pulled back from `X`. The upper-star comparison and `s ≫ g = g` identify the resulting coefficients
with the original ones. -/
noncomputable def compactPullbackOverEndOfComp (g : Y ⟶ X) [IsFinite g.left]
    (s : Y.left ⟶ Y.left) (hs : s ≫ g.left = g.left)
    (M : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    (boundedConstructibleLowerShriek ℓ (toPoint Y)).obj
        ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj M) ⟶
      (boundedConstructibleLowerShriek ℓ (toPoint Y)).obj
        ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj M) := by
  let t := overEndOfComp g s hs
  have : IsProper t.left := isProper_overEndOfComp g s hs
  exact (compactPullback ℓ t).app
      ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj M) ≫
    (boundedConstructibleLowerShriek ℓ (toPoint Y)).map
      ((boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ t g).inv.app M ≫
        eqToHom (by rw [overEndOfComp_comp g s hs]))

private noncomputable def lowerStarCompToPoint (g : Y ⟶ X) [IsProper g.left] :
    boundedConstructibleLowerStar ℓ g ⋙ boundedConstructibleLowerShriek ℓ (toPoint X) ≅
      boundedConstructibleLowerShriek ℓ (toPoint Y) :=
  Functor.isoWhiskerRight (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ g).symm
      (boundedConstructibleLowerShriek ℓ (toPoint X)) ≪≫
    boundedConstructibleLowerShriekCompToPoint ℓ g

private theorem compactPullbackOverEndOfComp_eq (g : Y ⟶ X) [IsFinite g.left]
    (s : Y.left ⟶ Y.left) (hs : s ≫ g.left = g.left)
    {α : boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g ⋙
        boundedConstructibleLowerStar ℓ g ⟶
      boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g ⋙
        boundedConstructibleLowerStar ℓ g}
    (hα : α = boundedConstructibleUnitTransport ℓ g (overEndOfComp g s hs)
      (overEndOfComp_comp g s hs))
    (M : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    (lowerStarCompToPoint ℓ g).inv.app
        ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj M) ≫
      (boundedConstructibleLowerShriek ℓ (toPoint X)).map (α.app M) ≫
      (lowerStarCompToPoint ℓ g).hom.app
        ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj M) =
    compactPullbackOverEndOfComp ℓ g s hs M := by
  subst α
  have : IsProper (overEndOfComp g s hs).left := isProper_overEndOfComp g s hs
  simpa only [compactPullbackOverEndOfComp, lowerStarCompToPoint, Iso.trans_inv,
    Iso.trans_hom, Functor.isoWhiskerRight_inv, Functor.isoWhiskerRight_hom, Iso.symm_inv,
    Iso.symm_hom, NatTrans.comp_app, Functor.whiskerRight_app, Category.assoc] using!
    compactPullback_unitTransport ℓ g (overEndOfComp g s hs) (overEndOfComp_comp g s hs) M

private theorem proEtaleGaloisTrace_factor (g : Y ⟶ X) [IsFinite g.left]
    [Etale g.left] [Surjective g.left] {Γ : Type u} [Group Γ] [Fintype Γ]
    {ρ : Γ → (Y.left ⟶ Y.left)} (hρ : ∀ a, ρ a ≫ g.left = g.left)
    (hmul : ∀ a b, ρ a ≫ ρ b = ρ (a * b)) (hgal : ProEtale.IsGaloisAction g.left ρ)
    (M : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    proEtaleGaloisTrace ℓ g hρ hmul hgal M =
      (lowerStarCompToPoint ℓ g).inv.app
          ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj M) ≫
        (boundedConstructibleLowerShriek ℓ (toPoint X)).map
          ((boundedConstructibleGaloisTrace ℓ g hρ hmul hgal).app M) := by
  simpa only [lowerStarCompToPoint, Iso.trans_inv, NatTrans.comp_app,
    Functor.isoWhiskerRight_inv, Iso.symm_inv, Functor.whiskerRight_app, Category.assoc] using!
    proEtaleGaloisTrace_eq ℓ g hρ hmul hgal M

private theorem compactPullback_factor (g : Y ⟶ X) [IsProper g.left]
    (M : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    (compactPullback ℓ g).app M =
      (boundedConstructibleLowerShriek ℓ (toPoint X)).map
          ((boundedConstructibleUpperStarLowerStarAdjunction ℓ g).unit.app M) ≫
        (lowerStarCompToPoint ℓ g).hom.app
          ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj M) :=
  compactPullback_app ℓ g M

/-- Assuming unit transport describes the derived action, the Galois trace followed by pullback
on compactly supported cohomology is the sum of the pullbacks along the action elements. -/
theorem proEtaleGaloisTrace_comp_compactPullback (hS : GaloisActionUnitTransport.{u} ℓ) (g : Y ⟶ X)
    [IsFinite g.left] [Etale g.left] [Surjective g.left] {Γ : Type u} [Group Γ] [Fintype Γ]
    {ρ : Γ → (Y.left ⟶ Y.left)} (hρ : ∀ a, ρ a ≫ g.left = g.left)
    (hmul : ∀ a b, ρ a ≫ ρ b = ρ (a * b)) (hgal : ProEtale.IsGaloisAction g.left ρ)
    (M : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    proEtaleGaloisTrace ℓ g hρ hmul hgal M ≫ (compactPullback ℓ g).app M =
      ∑ a, compactPullbackOverEndOfComp ℓ g (ρ a) (hρ a) M := by
  classical
  let F := boundedConstructibleLowerShriek ℓ (toPoint X)
  let _ : F.Additive := additive_boundedConstructibleLowerShriek ℓ (toPoint X)
  let K := (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj M
  let RgK := (boundedConstructibleLowerStar ℓ g).obj K
  let C := (boundedConstructibleLowerShriek ℓ (toPoint Y)).obj K
  let i := (lowerStarCompToPoint ℓ g).inv.app K
  let j := (lowerStarCompToPoint ℓ g).hom.app K
  refine map_norm F (L := RgK) (M := M) (R := RgK) (P := C) (Q := C) i j
    ((boundedConstructibleGaloisTrace ℓ g hρ hmul hgal).app M)
    ((boundedConstructibleUpperStarLowerStarAdjunction ℓ g).unit.app M)
    (fun a ↦ (boundedConstructibleGaloisAction ℓ g hρ a).app M)
    (fun a ↦ compactPullbackOverEndOfComp ℓ g (ρ a) (hρ a) M)
    (proEtaleGaloisTrace ℓ g hρ hmul hgal M) ((compactPullback ℓ g).app M) ?_ ?_ ?_ ?_
  · exact proEtaleGaloisTrace_factor ℓ g hρ hmul hgal M
  · change (compactPullback ℓ g).app M = F.map
        ((boundedConstructibleUpperStarLowerStarAdjunction ℓ g).unit.app M) ≫
      (lowerStarCompToPoint ℓ g).hom.app K
    exact compactPullback_factor ℓ g M
  · exact boundedConstructibleGaloisTrace_comp_unit ℓ g hρ hmul hgal M
  · intro a
    exact compactPullbackOverEndOfComp_eq ℓ g (ρ a) (hρ a) (hS g ρ hρ hmul hgal a) M

end Langlands.Geometry.LambdaAdicRealization
