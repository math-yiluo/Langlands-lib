import Langlands.Endoscopy.Global.AuxiliaryTwist
import Langlands.Endoscopy.Global.AuxiliaryTransport
import Langlands.Endoscopy.Global.AuxiliaryStronglyRegularProof
import Langlands.Stabilization.Geometric.CentralHeightProof
import Langlands.Global.AdelicGroupLocalPoints

/-! # Local and adelic transfer through the automorphic twist -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.Stabilization.Geometric
open Langlands.Endoscopy.Data

set_option autoImplicit false

namespace Langlands.Endoscopy.Global.Realization.QuasiSplitAuxiliary.Attached

variable {F : Type} [Field F] [NumberField F]
  {S : Setting F} {D : S.Datum} {R : Realization D}
  {pair : GlobalTorusPairingFamily F S.W} {C A : R.QuasiSplitAuxiliary}
  {P : Attached pair C} {Q : Attached pair A} {h : Hom P Q}
  {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {e : Z.Z.toGrp ⟶ S.twist.star.G}
  {J : CentralDualProjection S.projection.toMonoidHom S.dualModel e}

open AdelicGroupPoints

theorem insert_map {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine H.X.left] (f : G ⟶ H) (v : Place F)
    (z : PlaceGroupPoints F G v) :
    ofPlace F H v (G.affinePointsTarget f (placeCompletion F v) z) =
      AdelicGroupPoints.map F G H f (ofPlace F G v z) := by
  apply ext_atPlace F H
  intro w
  rw [atPlace_map]
  by_cases h : w = v
  · subst w
    rw [atPlace_ofPlace_same, atPlace_ofPlace_same]
  · rw [atPlace_ofPlace_of_ne F H v w h, atPlace_ofPlace_of_ne F G v w h, map_one]

def insertComponent (G : GlobalKGroup F) (i : G.Index) (v : Place F) :
    ((G.localGroup v).component ((G.localization v).index i)).points →*
      AdelicGroupPoints F (G.component i).G :=
  letI := (G.component i).reductive.isAffineHom
  letI := isAffine_of_isAffineHom (G.component i).G.X.hom
  (ofPlace F (G.component i).G v).comp ((G.localization v).component i).toPlacePoints

def insertCentral {G : GlobalKGroup F} (X : GlobalCentralTorus G) (v : Place F) :
    X.LocalPoints v →* AdelicGroupPoints F X.Z.toGrp :=
  letI : IsAffine X.Z.toGrp.X.left := X.induced.isAffine
  (ofPlace F X.Z.toGrp v).comp (X.toPlacePoints v)

theorem insert_embed {G : GlobalKGroup F} (X : GlobalCentralTorus G) (i : G.Index)
    (v : Place F) (z : X.LocalPoints v) :
    insertComponent G i v
        (rationalPoints.map ((X.localTorus v).embed ((G.localization v).index i)) z) =
      AdelicGroupPoints.map F _ _ (X.embed i) (insertCentral X v z) := by
  let _ : IsAffine X.Z.toGrp.X.left := X.induced.isAffine
  let _ := (G.component i).reductive.isAffineHom
  let _ := isAffine_of_isAffineHom (G.component i).G.X.hom
  simp only [insertComponent, insertCentral, MonoidHom.comp_apply, (centralHeight X).1]
  exact insert_map (X.embed i) v (X.toPlacePoints v z)

variable {G H : GlobalKGroup F} {X : GlobalCentralTorus G} {Y : GlobalCentralTorus H}

def localTorusMap (X : GlobalCentralTorus G) (Y : GlobalCentralTorus H)
    (k : X.Z ⟶ Y.Z) (v : Place F) :
    (X.localTorus v).Z.toGrp ⟶ (Y.localTorus v).Z.toGrp :=
  (X.identify v).inv ≫ (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).map
    (CommGroupScheme.groupHom k) ≫ (Y.identify v).hom

theorem insert_central_map (k : X.Z ⟶ Y.Z) (v : Place F) (z : X.LocalPoints v) :
    insertCentral Y v (rationalPoints.map (localTorusMap X Y k v) z) =
      AdelicGroupPoints.map F _ _ (CommGroupScheme.groupHom k) (insertCentral X v z) := by
  let _ : IsAffine X.Z.toGrp.X.left := X.induced.isAffine
  let _ : IsAffine Y.Z.toGrp.X.left := Y.induced.isAffine
  have he : Y.toPlacePoints v (rationalPoints.map (localTorusMap X Y k v) z) =
      affinePointsTarget X.Z.toGrp (CommGroupScheme.groupHom k) (placeCompletion F v)
        (X.toPlacePoints v z) := by
    have hz : rationalPoints.map (Y.identify v).inv
        (rationalPoints.map (localTorusMap X Y k v) z) =
        rationalPoints.map ((GroupScheme.baseChange
          (GaloisPointComparison.baseMap F (AtPlace F v))).map (CommGroupScheme.groupHom k))
          (rationalPoints.map (X.identify v).inv z) := by
      rw [rationalPoints_map_map, rationalPoints_map_map]
      simp only [localTorusMap, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    simp only [GlobalCentralTorus.toPlacePoints, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      hz, GaloisPointComparison.baseChangeCoeffEquiv_map]
    exact DFunLike.congr_fun (affinePointsTarget_naturality X.Z.toGrp (CommGroupScheme.groupHom k)
      (CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom)) _
  simp only [insertCentral, MonoidHom.comp_apply, he]
  exact insert_map (CommGroupScheme.groupHom k) v (X.toPlacePoints v z)

/-- The central character of a target is obtained from the canonical
extension for the fixed projection on the original side. -/
structure Side (P : Attached pair C) (ζ : Z.Character)
    (J : CentralDualProjection S.projection.toMonoidHom S.dualModel e) where
  central : C.toAuxiliary.Central Z
  projection : central.TorusProjection
  kernel : central.IsKernelCompatible projection P.proj
  original : central.IsDualCompatible J
  canonical : central.IsCanonicalExtension pair projection J central.extendedCharacter
  target : central.torus.Character
  character : central.IsTargetCharacter ζ target
  levels : TransferLevels C.H

def Side.setup (X : Side P ζ J) (s : TransferLevels S.G) : TransferSetup R ζ :=
  ⟨C.toAuxiliary, X.central, X.target, X.character, s, X.levels⟩

namespace Hom.Cocenter

variable (L : h.Cocenter) {U : Side P ζ J} {V : Side Q ζ J}
  (d : h.CentralMap U.central V.central U.projection V.projection)

def atLocal (v : Place F) : (C.toAuxiliary.localTarget v).points →* ℂˣ :=
  L.character.toMonoidHom.comp (insertComponent C.H C.index v)

def weight (v : Place F) : (C.toAuxiliary.localTarget v).points →* ℂˣ :=
  (L.atLocal v)⁻¹

def localK (v : Place F) : U.central.torus.LocalPoints v →* V.central.torus.LocalPoints v :=
  rationalPoints.map (localTorusMap U.central.torus V.central.torus d.k v)

theorem local_target {M : S.WeilModel} (hn : M.Normalized pair)
    (s : TransferLevels S.G) (v : Place F) (z : U.central.torus.LocalPoints v) :
    ((U.setup s).target v).χ z = L.atLocal v (((U.setup s).target v).embed () z) *
      ((V.setup s).target v).χ (localK d v z) := by
  change U.target.character (insertCentral U.central.torus v z) =
    L.character (insertComponent C.toAuxiliary.H C.index v
      (rationalPoints.map ((U.central.torus.localTorus v).embed
        ((C.toAuxiliary.H.localization v).index C.index)) z)) *
      V.target.character (insertCentral V.central.torus v
        (rationalPoints.map (localTorusMap U.central.torus V.central.torus d.k v) z))
  erw [insert_embed U.central.torus C.index v z, insert_central_map d.k v z]
  exact d.target L hn U.canonical V.canonical U.character V.character _

set_option maxHeartbeats 600000 in
theorem local_embed (s : TransferLevels S.G) (v : Place F) (z : U.central.torus.LocalPoints v) :
    h.toMap.localPoints v (((U.setup s).target v).embed () z) =
      ((V.setup s).target v).embed () (localK d v z) := by
  let b := GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))
  have he : (U.central.torus.localTorus v).embed (C.toAuxiliary.localIndex v) ≫
      h.toMap.localMap v = localTorusMap U.central.torus V.central.torus d.k v ≫
        (V.central.torus.localTorus v).embed (A.toAuxiliary.localIndex v) := by
    apply (cancel_epi (U.central.torus.identify v).hom).mp
    erw [← Category.assoc, U.central.torus.localizes v C.toAuxiliary.index]
    change (b.map (U.central.torus.embed C.toAuxiliary.index) ≫ (C.toAuxiliary.localIso v).hom) ≫
      ((C.toAuxiliary.localIso v).inv ≫ b.map h.map ≫ (A.toAuxiliary.localIso v).hom) = _
    erw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, ← Functor.map_comp]
    unfold localTorusMap
    erw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, V.central.torus.localizes,
      ← Category.assoc, ← Functor.map_comp, d.embed]
    rfl
  exact (rationalPoints_map_map ((U.central.torus.localTorus v).embed (C.toAuxiliary.localIndex v))
    (h.toMap.localMap v) z).trans
    ((congrArg (fun f => rationalPoints.map f z) he).trans (rationalPoints_map_map
      (localTorusMap U.central.torus V.central.torus d.k v)
      ((V.central.torus.localTorus v).embed (A.toAuxiliary.localIndex v)) z).symm)

variable (s : TransferLevels S.G)

def finiteValue (V : Side Q ζ J) (p : FinitePlace F)
    (g : ((V.setup s).target (.inr p)).Test) (y : (C.toAuxiliary.localTarget (.inr p)).points) :
    ℂ :=
  (L.weight (.inr p) y).val *
    ((V.setup s).target (.inr p)).eval () (h.toMap.localPoints (.inr p) y) g

def jointValue (U : Side P ζ J) (V : Side Q ζ J) (g : (V.setup s).target.infinite.Test)
    (y : (U.setup s).target.infinite.Points (fun _ => ())) : ℂ :=
  (∏ w, (L.weight (.inl w) (y w)).val) *
    (g (fun _ => ())).val (fun w => h.toMap.localPoints (.inl w) (y w))

set_option maxHeartbeats 600000 in
theorem local_multiplier {M : S.WeilModel} (hn : M.Normalized pair)
    (v : Place F) (z : U.central.torus.LocalPoints v)
    (y : (((U.setup s).target v).C ()).points) :
    (L.weight v (((U.setup s).target v).embed () z * y)).val *
        ((((V.setup s).target v).χ (localK d v z))⁻¹ : ℂˣ).val =
      ((((U.setup s).target v).χ z)⁻¹ : ℂˣ).val * (L.weight v y).val := by
  let x := ((U.setup s).target v).embed () z
  let c := ((V.setup s).target v).χ (localK d v z)
  have hm := map_mul (L.weight v) x y
  have ht : (((U.setup s).target v).χ z)⁻¹ = L.weight v x * c⁻¹ :=
    (congrArg Inv.inv (L.local_target d hn s v z)).trans (mul_inv _ _)
  exact (congrArg (fun t : ℂˣ => t.val * (c⁻¹).val) hm).trans
    ((mul_right_comm (L.weight v x).val (L.weight v y).val (c⁻¹).val).trans
      (congrArg (fun t : ℂˣ => t.val * (L.weight v y).val) ht.symm))

set_option maxHeartbeats 800000 in
include d in
theorem finite_central {M : S.WeilModel} (hn : M.Normalized pair)
    (p : FinitePlace F) (g : ((V.setup s).target (.inr p)).Test)
    (z : U.central.torus.LocalPoints (.inr p)) (y : (((U.setup s).target (.inr p)).C ()).points) :
    L.finiteValue s V p g (((U.setup s).target (.inr p)).embed () z * y) =
      ((((U.setup s).target (.inr p)).χ z)⁻¹ : ℂˣ).val * L.finiteValue s V p g y := by
  unfold finiteValue
  erw [map_mul (h.toMap.localPoints (.inr p)), local_embed d s, LocalTestData.eval_central]
  exact (mul_assoc _ _ _).symm.trans
    ((congrArg (· * ((V.setup s).target (.inr p)).eval () (h.toMap.localPoints (.inr p) y) g)
      (L.local_multiplier d s hn (.inr p) z y)).trans (mul_assoc _ _ _))

set_option maxHeartbeats 600000 in
include d in
theorem joint_central {M : S.WeilModel} (hn : M.Normalized pair)
    (g : (V.setup s).target.infinite.Test) (z : (U.setup s).target.infinite.Center)
    (y : (U.setup s).target.infinite.Points (fun _ => ())) :
    L.jointValue s U V g ((U.setup s).target.infinite.translate (fun _ => ()) z y) =
      (U.setup s).target.infinite.multiplier z * L.jointValue s U V g y := by
  let z' : (V.setup s).target.infinite.Center := fun w => localK d (.inl w) (z w)
  let y' : (V.setup s).target.infinite.Points (fun _ => ()) :=
    fun w => h.toMap.localPoints (.inl w) (y w)
  let t := (U.setup s).target.infinite.translate (fun _ => ()) z y
  have he : (fun w => h.toMap.localPoints (.inl w) (t w)) =
      (V.setup s).target.infinite.translate (fun _ => ()) z' y' := by
    funext w
    exact (map_mul (h.toMap.localPoints (.inl w)) _ _).trans
      (congrArg (· * y' w) (local_embed d s (.inl w) (z w)))
  have hw : (∏ w, (L.weight (.inl w) (t w)).val) *
      (V.setup s).target.infinite.multiplier z' =
      (U.setup s).target.infinite.multiplier z * (∏ w, (L.weight (.inl w) (y w)).val) := by
    unfold InfiniteData.multiplier
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => L.local_multiplier d s hn (.inl w) (z w) (y w)
  unfold jointValue
  rw [he, (g (fun _ => ())).property.2.2.1 z' y', ← mul_assoc, hw, mul_assoc]

attribute [local instance] Component.pointTopology

/-- Analytic and level conditions for the explicit functions. Central
equivariance is derived separately from the two projections. -/
structure Analytic (U : Side P ζ J) (V : Side Q ζ J) : Prop where
  finite : ∀ (p : FinitePlace F) (g : ((V.setup s).target (.inr p)).Test),
    let T := (U.setup s).target (.inr p)
    L.finiteValue s V p g ∈ LocalTestData.smooth (.inr p) (T.C ()) (T.K ()) ∧
      ∃ B : Set (T.C ()).points, IsCompact B ∧ ∀ y : (T.C ()).points, L.finiteValue s V p g y ≠ 0 →
        ∃ z, T.embed () z * y ∈ B
  joint : ∀ g : (V.setup s).target.infinite.Test,
    let T := (U.setup s).target.infinite
    let j : T.Label := fun _ => ()
    L.jointValue s U V g ∈ T.smooth j ∧
      L.jointValue s U V g ∈ LocalTestData.biFinite (T.level j) ∧
      ∃ B : Set (T.Points j), IsCompact B ∧ ∀ y, L.jointValue s U V g y ≠ 0 →
        ∃ z, T.translate j z y ∈ B
  integral : ∃ E : Finset (Place F), ∀ v ∉ E,
    (∀ y ∈ ((U.setup s).target v).K (),
      h.toMap.localPoints v y ∈ ((V.setup s).target v).K () ∧ L.weight v y = 1) ∧
    ∀ y : (((U.setup s).target v).C ()).points,
      (∃ z, ((V.setup s).target v).embed () z *
        (show (((V.setup s).target v).C ()).points from h.toMap.localPoints v y) ∈
      ((V.setup s).target v).K ()) →
      ∃ z', ((U.setup s).target v).embed () z' * y ∈ ((U.setup s).target v).K ()

variable {M : S.WeilModel}

def finiteOp (d : h.CentralMap U.central V.central U.projection V.projection)
    (hn : M.Normalized pair) (H : L.Analytic s U V) (p : FinitePlace F) :
    ((V.setup s).target (.inr p)).Test →ₗ[ℂ] ((U.setup s).target (.inr p)).Test where
  toFun g := fun _ => ⟨L.finiteValue s V p g, (H.finite p g).1,
    L.finite_central d s hn p g, (H.finite p g).2⟩
  map_add' g g' := by
    funext i
    apply Subtype.ext
    funext y
    exact mul_add _ _ _
  map_smul' c g := by
    funext i
    apply Subtype.ext
    funext y
    exact mul_left_comm _ c _

def jointOp (d : h.CentralMap U.central V.central U.projection V.projection)
    (hn : M.Normalized pair) (H : L.Analytic s U V) :
    (V.setup s).target.infinite.Test →ₗ[ℂ] (U.setup s).target.infinite.Test where
  toFun g := fun _ => ⟨L.jointValue s U V g, (H.joint g).1, (H.joint g).2.1,
    L.joint_central d s hn g, (H.joint g).2.2⟩
  map_add' g g' := by
    funext i
    apply Subtype.ext
    funext y
    exact mul_add _ _ _
  map_smul' c g := by
    funext i
    apply Subtype.ext
    funext y
    exact mul_left_comm _ c _

/-- Pullback on the actual blocks with the inverse of the localized
character as multiplier. -/
def weighted (d : h.CentralMap U.central V.central U.projection V.projection)
    (hn : M.Normalized pair) (H : L.Analytic s U V) :
    TransferSetup.WeightedPullback (T := V.setup s) (T' := U.setup s) h.toMap where
  χ := L.weight
  op
    | none => L.jointOp s d hn H
    | some p => L.finiteOp s d hn H p
  finite _ _ _ := rfl
  joint _ _ := rfl
  integral := H.integral

theorem weight_trivial (hn : M.Normalized pair) (ht : h.ratio = 1)
    (v : Place F) (y : (C.toAuxiliary.localTarget v).points) :
    (L.trivial ht).weight v y = 1 := by
  change ((L.trivial ht).character (insertComponent C.H C.index v y))⁻¹ = 1
  rw [L.trivial_character hn ht, inv_one]

variable {L s} (hn : M.Normalized pair) (H : L.Analytic s U V)
  (E : TransferData (V.setup s))
  (E' : TransferData ((U.setup s).withSource (V.setup s).sourceLevels))

include E E' in
theorem units :
    ∀ᶠ i in Filter.cofinite, (L.weighted s d hn H).op i ((V.setup s).target.unit i) =
      (U.setup s).target.unit i :=
  (L.weighted s d hn H).units E E'

variable (m : E.AuxiliaryComparison (T' := U.setup s) E'
  Auxiliary.stronglyRegularStatement (L.weighted s d hn H))
  (a : E.Hypotheses) (b : E'.Hypotheses)

/-- Transfer at a finite set of places, with the same source test. -/
theorem atPlaces {W : Finset (Place F)} (hW : E'.exceptional ⊆ W)
    {f : (V.setup s).source.At W} {g : (V.setup s).target.At W}
    (t : IsTransferAt E W f g) :
    IsTransferAt E' W f ((m.target a b).finite (blocks W) g) :=
  m.atPlaces a b hW t

set_option maxHeartbeats 1000000 in
/-- The adelic change of transfer with the source reindexed at the
new exceptional set. -/
theorem adelic {f : (V.setup s).source.Test E.exceptional}
    {g : (V.setup s).target.Test E.exceptional} (t : IsTransfer E f g) :
    IsTransfer E' (m.source.adelic E.indices E'.indices f)
      ((m.target a b).adelic E.indices E'.indices g) :=
  m.adelic a b t

set_option maxHeartbeats 1000000 in
theorem transpose (r : E'.stable.family.Q E'.indices →ₗ[ℂ] ℂ)
    (x : E.ordinary.family.Q E.indices) :
    E'.pullback b r (m.source.adelicQ E.indices E'.indices x) =
      E.pullback a (r.comp ((m.target a b).adelicQ E.indices E'.indices)) x :=
  m.transpose a b r x

end Hom.Cocenter
end Langlands.Endoscopy.Global.Realization.QuasiSplitAuxiliary.Attached
