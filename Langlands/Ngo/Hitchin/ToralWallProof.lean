import Langlands.Ngo.Hitchin.ToralWall
import Langlands.GroupScheme.Cartier.FiniteDualSpectrum
import Langlands.GroupScheme.Rational.TorusActionPoints
import Langlands.AlgebraicGeometry.Modules.OpenCoverHomGluing
import Langlands.AlgebraicGeometry.Modules.PullbackSectionOpenProof
import Langlands.AlgebraicGeometry.Picard.RigidifiedTrivialPullback

/-! # Sections defining the root walls and fixed points of reflections -/

noncomputable section

universe u v w z

open AlgebraicGeometry CategoryTheory Opposite
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard Langlands.SchemeModule
open Langlands.SchemeModule.RigidifiedModule Langlands.Scheme.Modules

namespace Langlands.Ngo.Hitchin

attribute [local instance] finite_weylGroup

namespace ToralWall

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {Θ : Type v} [Group Θ] {S : Scheme.{u}} {ρ : EtaleRightTorsor S Θ}
  {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] {I : Type w} {N : Type z}
  [AddCommGroup N] {Q : RootDatum I M N} {f : S ⟶ Spec (CommRingCat.of R)}
  {a : Θ →* Q.Aut} [Finite I] {A : ToralTwist f ρ a} {δ : ToralDilation R Q}
  (E : A.Dilation δ) (D : LineBundle S) {Z Y V : Over S}

section Split

open Langlands.GroupScheme.Cartier.FiniteDual

variable {T : Over (Spec (CommRingCat.of R))}

private def value (x : T ⟶ toralSpace R M) (m : M) : Γ(T.left, ⊤) :=
  x.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of (toralAlgebra R M))).inv (toralLinear R m))

private lemma value_eq (x : T ⟶ toralSpace R M) (m : M) :
    value x m = (specHomEquiv T (toralAlgebra R M)).symm x (toralLinear R m) := by
  exact (Corepresented.adjunction_homEquiv_symm_apply x (toralLinear R m)).symm

private lemma unit_gm (T : Over (Spec (CommRingCat.of R))) (r : (sections T)ˣ) :
    (algΓAlgSpecAdjunction (CommRingCat.of R)).unit.app T ≫
      (Gm.affinePointsEquiv (R := CommRingCat.of (sections T))
        (specOver (CommRingCat.of R) (sections T)).hom).symm r = (Gm.pointsEquiv _ T).symm r := by
  apply (Gm.pointsEquiv _ T).injective
  rw [Gm.pointsEquiv_naturality, MulEquiv.apply_symm_apply]
  apply Units.ext
  change ((algΓAlgSpecAdjunction (CommRingCat.of R)).unit.app T).left.appTop
    (Gm.pointsEquiv _ (specOver (CommRingCat.of R) (sections T))
      ((Gm.affinePointsEquiv (R := CommRingCat.of (sections T))
        (specOver (CommRingCat.of R) (sections T)).hom).symm r)).val = _
  unfold Gm.affinePointsEquiv
  erw [MulEquiv.symm_trans_apply, MulEquiv.apply_symm_apply]
  exact Corepresented.unit_appTop_ΓSpecIso_inv T r.val

/-- Factor both points through the affinization of the test scheme. -/
private lemma value_scale (δ : ToralDilation R Q) (r : Γ(T.left, ⊤)ˣ)
    (x : T ⟶ toralSpace R M) (m : M) :
    value (δ.spaceAction.act ((Gm.pointsEquiv _ T).symm r) x) m = r.val * value x m := by
  obtain ⟨b, rfl⟩ := (specHomEquiv T (toralAlgebra R M)).surjective x
  have h : δ.spaceAction.act ((Gm.pointsEquiv _ T).symm r) (specHomEquiv T _ b) =
      specHomEquiv T _ (dilateToralPoint (A := sections T) r.val b) := by
    rw [specHomEquiv_apply, specHomEquiv_apply, ← unit_gm T r, ← SchemeAction.naturality]
    exact congrArg (_ ≫ ·) (δ.linear (sections T) r b)
  rw [h, value_eq, value_eq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact dilateToralPoint_linear (A := sections T) r.val b m

omit [Finite I] in
/-- The inverse automorphism acting on functions is the same reflection. -/
private lemma reflection_fixed (Q : RootDatum I M N) (i : I) (x : T ⟶ toralSpace R M)
    (h : value x (Q.root i) = 0) :
    x ≫ (toralSpaceTransport R Q (RootPairing.weylGroup.ofIdx Q i).val).asIso.hom = x := by
  rw [value_eq] at h
  apply (specHomEquiv T (toralAlgebra R M)).symm.injective
  rw [toralSpaceTransport_hom, show (RootPairing.weylGroup.ofIdx Q i).val⁻¹ =
    (RootPairing.weylGroup.ofIdx Q i).val from RootPairing.Equiv.reflection_inv Q i]
  erw [specHomEquiv_postcomp]
  apply toralAlgHom_ext
  intro m
  rw [AlgHom.comp_apply, toralTransport_linear]
  have hm : toralLinear R (Q.reflection i m) =
      toralLinear R m - Q.coroot' i m • toralLinear R (Q.root i) := by
    unfold toralLinear
    rw [Q.reflection_apply, TensorProduct.tmul_sub, TensorProduct.tmul_smul, map_sub, map_zsmul]
  erw [hm, map_sub, map_zsmul, h, smul_zero, sub_zero]

end Split

private lemma value_pull (g : Y ⟶ Z) (e : LineFrame D Z) (s : ρ.F.obj (op Z))
    (t : Z ⟶ twistedBundle (.ofGm E.spaceAction) D) (i : I) :
    g.left.appTop (framedRootValue E D e s t i) =
      framedRootValue E D (e.restrict g) (ρ.F.map g.op s) (g ≫ t) i := by
  let x := (scalarTwist (.ofGm E.spaceAction) D).chart e t
  have h : (A.space.chart (ρ.F.map g.op s)).symm (g ≫ x) = g ≫ (A.space.chart s).symm x := by
    apply (A.space.chart _).injective
    rw [Equiv.apply_symm_apply, A.space.naturality, Equiv.apply_symm_apply]
  unfold framedRootValue
  dsimp only
  rw [← LineTwist.chart_natural, h, Over.comp_left, Category.assoc]
  rfl

private lemma value_change (e d : LineFrame D Z) (s : ρ.F.obj (op Z))
    (t : Z ⟶ twistedBundle (.ofGm E.spaceAction) D) (i : I) :
    framedRootValue E D d s t i = (e.ratio d).val * framedRootValue E D e s t i := by
  unfold framedRootValue
  dsimp only
  rw [LineTwist.chart_change _ e d, Dilation.ofGm_act]
  obtain ⟨x, hx⟩ := (A.space.chart s).surjective ((scalarTwist (.ofGm E.spaceAction) D).chart e t)
  rw [← hx, E.space_chart, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  let c := (Over.mapPullbackAdj f).homEquiv Z (toralSpace R M)
  change value (c.symm (ToralTwist.relativeAct δ.spaceAction _ x)) (Q.root i) = _
  unfold ToralTwist.relativeAct c
  rw [Equiv.symm_apply_apply, MulEquiv.apply_symm_apply, value_scale]
  rfl

private lemma act_fixed (W : A.Weyl) (α : SchemeAction W.group (twistedBundle (.ofGm E.spaceAction) D))
    (ha : IsLineTwistedAction E D W α) (e : LineFrame D Z) (s : ρ.F.obj (op Z))
    (t : Z ⟶ twistedBundle (.ofGm E.spaceAction) D) (i : I) (h : framedRootValue E D e s t i = 0) :
    α.act (W.chart s (ConstantFinite.point Z (RootPairing.weylGroup.ofIdx Q i))) t = t := by
  let c := (scalarTwist (.ofGm E.spaceAction) D).chart e
  apply c.injective
  rw [ha Z e]
  let x := (A.space.chart s).symm (c t)
  have hx : c t = A.space.chart s x := (Equiv.apply_symm_apply _ _).symm
  change W.action.act _ (c t) = c t
  rw [hx, W.action_chart]
  apply congrArg (A.space.chart s)
  apply ((Over.mapPullbackAdj f).homEquiv Z (toralSpace R M)).symm.injective
  rw [Adjunction.homEquiv_naturality_right_symm]
  exact reflection_fixed Q i _ h

section Descent

open OpenCoverHomGluing
local notation "pb" => Scheme.Modules.pullback

private abbrev Sect (D : LineBundle S) (Z : Over S) :=
  structureModule Z.left ⟶ (pb Z.hom).obj D.obj

variable {D}

private def pull (g : Y ⟶ Z) (b : Sect D Z) : Sect D Y :=
  (pullbackUnitIso g.left).inv ≫ (pb g.left).map b ≫
    (compIso g.left Z.hom Y.hom g.w D.obj).hom

private def expand (e : LineFrame D Z) (r : Γ(Z.left, ⊤)) : Sect D Z :=
  structureMulHom r ≫ e.inv

private lemma expand_change (e d : LineFrame D Z) (r : Γ(Z.left, ⊤)) :
    expand d ((e.ratio d).val * r) = expand e r := by
  rw [← cancel_mono d.hom, expand, expand, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc]
  apply structureEnd_ext
  rw [structureEndValue_mulHom, structureEndValue_comp, structureEndValue_mulHom, mul_comm]
  rfl

private lemma pull_expand (g : Y ⟶ Z) (e : LineFrame D Z) (r : Γ(Z.left, ⊤)) :
    pull g (expand e r) = expand (e.restrict g) (g.left.appTop r) := by
  rw [← cancel_mono (e.restrict g).hom, expand, expand, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  simp only [pull, LineFrame.restrict, evaluateFrame, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc (pb g.left) e.inv, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, pullback_structureEnd_eq_mulHom, structureEndValue_mulHom]

/-- Write a section on a test as a map between pullbacks of the two fixed modules on `Z`. -/
private def raw (g : Y ⟶ Z) (b : Sect D Y) :
    (pb g.left).obj (structureModule Z.left) ⟶ (pb g.left).obj ((pb Z.hom).obj D.obj) :=
  (pullbackUnitIso g.left).hom ≫ b ≫ (compIso g.left Z.hom Y.hom g.w D.obj).inv

private lemma pull_eq_iff (g : Y ⟶ Z) (b : Sect D Z) (c : Sect D Y) :
    pull g b = c ↔ (pb g.left).map b = raw g c := by
  rw [pull, raw, Iso.inv_comp_eq, ← Category.assoc _ c, Iso.eq_comp_inv]

/-- Compatibility with composition in the form needed on overlaps. -/
private lemma raw_comp (g : Y ⟶ Z) (k : V ⟶ Y) (l : V ⟶ Z) (h : k ≫ g = l)
    (b : Sect D Y) :
    (pb k.left).map (raw g b) ≫ compHom k.left g.left l.left (congrArg CommaMorphism.left h)
        ((pb Z.hom).obj D.obj) =
      compHom k.left g.left l.left (congrArg CommaMorphism.left h) (structureModule Z.left) ≫
        raw l (pull k b) := by
  have e : k.left ≫ g.left = l.left := congrArg CommaMorphism.left h
  rw [← cancel_epi ((pullbackUnitIso k.left).inv ≫ (pb k.left).map (pullbackUnitIso g.left).inv),
    ← cancel_mono (compIso l.left Z.hom V.hom l.w D.obj).hom]
  simp only [Category.assoc, compIso_hom]
  have hu : (pullbackUnitIso k.left).inv ≫ (pb k.left).map (pullbackUnitIso g.left).inv ≫
      compHom k.left g.left l.left e (structureModule Z.left) = (pullbackUnitIso l.left).inv :=
    pullbackUnitIso_inv_compHom k.left g.left l.left e
  rw [reassoc_of% hu,
    compHom_assoc k.left g.left Z.hom l.left Y.hom V.hom e g.w l.w k.w]
  simp only [raw, pull, Functor.map_comp, Category.assoc, ← compIso_hom, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [← Functor.map_comp_assoc (pb k.left) (pullbackUnitIso g.left).inv, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp,
    ← Functor.map_comp_assoc (pb k.left) (compIso g.left Z.hom Y.hom g.w D.obj).inv,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

private lemma raw_square {U : Over S} (g : Y ⟶ Z) (q : V ⟶ Z) (k : U ⟶ Y) (j : U ⟶ V)
    (h : k ≫ g = j ≫ q) (b : Sect D Y) (c : Sect D V) (bc : pull k b = pull j c) :
    (pb k.left).map (raw g b) ≫ (squarePullbackIso q.left k.left j.left g.left
        (congrArg CommaMorphism.left h) ((pb Z.hom).obj D.obj)).hom =
      (squarePullbackIso q.left k.left j.left g.left (congrArg CommaMorphism.left h)
        (structureModule Z.left)).hom ≫ (pb j.left).map (raw q c) := by
  have he : k.left ≫ g.left = j.left ≫ q.left := congrArg CommaMorphism.left h
  have hk := raw_comp g k (k ≫ g) rfl b
  have hj := raw_comp q j (k ≫ g) h.symm c
  simp only [Over.comp_left] at hk hj
  rw [← cancel_mono (compHom j.left q.left (k.left ≫ g.left) he.symm ((pb Z.hom).obj D.obj)),
    Category.assoc, Category.assoc, squarePullbackIso_hom_compHom, hk, hj,
    ← Category.assoc, squarePullbackIso_hom_compHom, bc]

private def toTest (Z : Over S) {X : Scheme.{u}} (u : X ⟶ Z.left) :
    Over.mk (u ≫ Z.hom) ⟶ Z := Over.homMk u rfl

private def frameCover (D : LineBundle S) (Z : Over S) : Z.left.OpenCover.{u} :=
  (lineFrameCover D).pullback₁ Z.hom

private def frameAt (D : LineBundle S) (Z : Over S) (i : (frameCover D Z).I₀) :
    LineFrame D (Over.mk ((frameCover D Z).f i ≫ Z.hom)) :=
  (localFrame D i).restrict (Over.homMk ((lineFrameCover D).pullbackHom Z.hom i)
    ((lineFrameCover D).pullbackHom_map Z.hom i))

private lemma square_natural {X X' Y Y' : Scheme.{u}}
    (p : X ⟶ Y) (k : X' ⟶ Y') (j : X' ⟶ X) (g : Y' ⟶ Y)
    (h : k ≫ g = j ≫ p) {B C : Y.Modules} (b : B ⟶ C) :
    (pb k).map ((pb g).map b) ≫ (squarePullbackIso p k j g h C).hom =
      (squarePullbackIso p k j g h B).hom ≫ (pb j).map ((pb p).map b) :=
  (Scheme.Modules.pullbackComp k g ≪≫ Scheme.Modules.pullbackCongr h ≪≫
    (Scheme.Modules.pullbackComp j p).symm).hom.naturality b

private lemma hom_ext {X : Scheme.{u}} (𝒰 : X.OpenCover.{u}) {B C : X.Modules}
    (b c : B ⟶ C) (h : ∀ i, (pb (𝒰.f i)).map b = (pb (𝒰.f i)).map c) : b = c :=
  (openCoverHomGluing X 𝒰 B C (fun i => (pb (𝒰.f i)).map c)
    (fun _ _ => square_natural _ _ _ _ Limits.pullback.condition c)).unique h (fun _ => rfl)

variable (s : ∀ {Y : Over S}, (Y ⟶ Z) → LineFrame D Y → Sect D Y)
  (hs : ∀ {Y V : Over S} (g : Y ⟶ Z) (k : V ⟶ Y) (e : LineFrame D Y) (d : LineFrame D V),
    pull k (s g e) = s (k ≫ g) d)

include hs in
private lemma overlap {X : Scheme.{u}} (g : Y ⟶ Z) (q : V ⟶ Z)
    (k : X ⟶ Y.left) (j : X ⟶ V.left) (h : k ≫ g.left = j ≫ q.left)
    (e : LineFrame D Y) (d : LineFrame D V) :
    (pb k).map (raw g (s g e)) ≫ (squarePullbackIso q.left k j g.left h
        ((pb Z.hom).obj D.obj)).hom =
      (squarePullbackIso q.left k j g.left h (structureModule Z.left)).hom ≫
        (pb j).map (raw q (s q d)) := by
  let r := toTest Y k
  let u : Over.mk (k ≫ Y.hom) ⟶ V := Over.homMk j (by
    rw [← Over.w q, ← Category.assoc, ← h, Category.assoc, Over.w g]
    rfl)
  have he : r ≫ g = u ≫ q := by ext1; exact h
  apply raw_square g q r u he
  rw [hs _ _ _ (e.restrict r), hs _ _ _ (e.restrict r), he]

/-- Equality after pullback to a cover can be tested against a system of local maps. -/
private lemma compare {X T : Scheme.{u}} (𝒰 : X.OpenCover.{u}) {B C : X.Modules}
    (b : B ⟶ C) (g : T ⟶ X) (c : (pb g).obj B ⟶ (pb g).obj C)
    (h : ∀ i {U : Scheme.{u}} (k : U ⟶ T) (j : U ⟶ 𝒰.X i) (w : k ≫ g = j ≫ 𝒰.f i),
      (pb k).map c ≫ (squarePullbackIso (𝒰.f i) k j g w C).hom =
        (squarePullbackIso (𝒰.f i) k j g w B).hom ≫ (pb j).map ((pb (𝒰.f i)).map b)) :
    (pb g).map b = c := by
  apply hom_ext (𝒰.pullback₁ g)
  intro i
  let k := (𝒰.pullback₁ g).f i
  let j := 𝒰.pullbackHom g i
  have w : k ≫ g = j ≫ 𝒰.f i := (𝒰.pullbackHom_map g i).symm
  exact (cancel_mono (squarePullbackIso (𝒰.f i) k j g w C).hom).mp
    ((square_natural _ _ _ _ w b).trans (h i k j w).symm)

private def onTest {X : Scheme.{u}} (g : X ⟶ Z.left)
    (e : LineFrame D (Over.mk (g ≫ Z.hom))) :
    (pb g).obj (structureModule Z.left) ⟶ (pb g).obj ((pb Z.hom).obj D.obj) :=
  raw (toTest Z g) (s (toTest Z g) e)

include hs in
private lemma glue (𝒰 : Z.left.OpenCover.{u})
    (e : ∀ i, LineFrame D (Over.mk (𝒰.f i ≫ Z.hom))) :
    ∃! b : Sect D Z, ∀ i, (pb (𝒰.f i)).map b = onTest s (𝒰.f i) (e i) := by
  apply openCoverHomGluing Z.left 𝒰 (structureModule Z.left) ((pb Z.hom).obj D.obj)
  intro i j
  exact overlap s hs (toTest Z (𝒰.f i)) (toTest Z (𝒰.f j))
    (Limits.pullback.fst (𝒰.f i) (𝒰.f j)) (Limits.pullback.snd (𝒰.f i) (𝒰.f j))
    Limits.pullback.condition (e i) (e j)

include hs in
/-- Glue the maps on a frame cover, then verify the prescribed value on every
framed test by pulling the same cover back to it. -/
private lemma descend (𝒰 : Z.left.OpenCover.{u})
    (e : ∀ i, LineFrame D (Over.mk (𝒰.f i ≫ Z.hom))) :
    ∃! b : Sect D Z, ∀ {Y : Over S} (g : Y ⟶ Z) (d : LineFrame D Y), pull g b = s g d := by
  obtain ⟨b, hb, hu⟩ := glue s hs 𝒰 e
  refine ⟨b, ?_, fun c hc => hu c fun i => (pull_eq_iff (toTest Z (𝒰.f i)) c _).mp
    (hc (toTest Z (𝒰.f i)) (e i))⟩
  intro Y g d
  rw [pull_eq_iff]
  apply compare 𝒰 b g.left
  intro i U k j h
  rw [hb]
  exact overlap s hs g (toTest Z (𝒰.f i)) k j h d (e i)

end Descent
variable (s : ρ.F.obj (op Z)) (t : Z ⟶ twistedBundle (.ofGm E.spaceAction) D) (i : I)

private def localRoot (g : Y ⟶ Z) (e : LineFrame D Y) : Sect D Y :=
  expand e (framedRootValue E D e (ρ.F.map g.op s) (g ≫ t) i)

private lemma localRoot_pull (g : Y ⟶ Z) (k : V ⟶ Y) (e : LineFrame D Y) (d : LineFrame D V) :
    pull k (localRoot E D s t i g e) = localRoot E D s t i (k ≫ g) d := by
  rw [localRoot, localRoot, pull_expand, value_pull, ← Functor.map_comp_apply, ← op_comp,
    Category.assoc, value_change E D (e.restrict k) d, expand_change]

private lemma represents_iff (b : Sect D Z) :
    RepresentsRoot E D s t i b ↔ ∀ {Y : Over S} (g : Y ⟶ Z) (e : LineFrame D Y),
      pull g b = localRoot E D s t i g e := by
  have h (Y : Over S) (g : Y ⟶ Z) (e : LineFrame D Y) :
      pull g b = localRoot E D s t i g e ↔
      (pullbackUnitIso g.left).inv ≫ (Scheme.Modules.pullback g.left).map b ≫
        (compIso g.left Z.hom Y.hom g.w D.obj).hom ≫ e.hom =
        structureMulHom (framedRootValue E D e (ρ.F.map g.op s) (g ≫ t) i) := by
    rw [localRoot, expand, Iso.eq_comp_inv, pull, Category.assoc, Category.assoc]
  exact ⟨fun hb Y g e => (h Y g e).mpr (hb Y g e), fun hb Y g e => (h Y g e).mp (hb g e)⟩

private lemma exists_root : ∃! b, RepresentsRoot E D s t i b := by
  obtain ⟨b, hb, hu⟩ := descend (localRoot E D s t i) (localRoot_pull E D s t i)
    (frameCover D Z) (frameAt D Z)
  exact ⟨b, (represents_iff E D s t i b).mpr hb, fun c hc => hu c
    ((represents_iff E D s t i c).mp hc)⟩

private lemma value_zero (b : Sect D Z) (hb : RepresentsRoot E D s t i b)
    (g : Y ⟶ Z) (h : (Scheme.Modules.pullback g.left).map b = 0)
    (k : V ⟶ Y) (e : LineFrame D V) :
    framedRootValue E D e (ρ.F.map (k ≫ g).op s) ((k ≫ g) ≫ t) i = 0 := by
  have hz : (Scheme.Modules.pullback (k ≫ g).left).map b = 0 := by
    rw [Over.comp_left, ← cancel_epi (compHom k.left g.left (k.left ≫ g.left) rfl
      (structureModule Z.left)), compHom_naturality, h, Functor.map_zero,
      Limits.zero_comp, Limits.comp_zero]
  have he := hb V (k ≫ g) e
  rw [hz, Limits.zero_comp, Limits.comp_zero] at he
  rw [← structureEndValue_mulHom
    (framedRootValue E D e (ρ.F.map (k ≫ g).op s) ((k ≫ g) ≫ t) i), ← he]
  rfl

private lemma framed_ext {B : Over S} (x y : Y ⟶ B)
    (h : ∀ {V : Over S} (k : V ⟶ Y), LineFrame D V → k ≫ x = k ≫ y) : x = y := by
  ext1
  apply (frameCover D Y).hom_ext
  intro j
  exact congrArg CommaMorphism.left (h (toTest Y ((frameCover D Y).f j)) (frameAt D Y j))

end ToralWall

open ToralWall in
/-- Root evaluation defines the wall section and the corresponding reflection fixes
all tests on which that section vanishes. -/
theorem toralWallSection : ToralWallSectionStatement.{u,v,w,z} := by
  intro Θ _ S ρ R _ M _ I N _ Q f a _ A δ E D Z s t i
  refine ⟨exists_root E D s t i, ?_⟩
  intro b hb W α ha Y g h
  apply framed_ext D
  intro V k e
  rw [SchemeAction.naturality, ← Category.assoc k g, ← Category.assoc k g t, W.naturality,
    ConstantFinite.comp_point]
  exact act_fixed E D W α ha e _ _ i (value_zero E D s t i b hb g h k e)

end Langlands.Ngo.Hitchin
