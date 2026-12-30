import Langlands.Ngo.Hitchin.BunSpreading
import Langlands.Ngo.Hitchin.Cameral
import Langlands.AlgebraicGeometry.GroupSchemeShear
import Langlands.AlgebraicGeometry.SchemeLimitRelativePropertyProof
import Langlands.AlgebraicGeometry.SchemeLimitAffineProof
import Langlands.AlgebraicGeometry.SchemeLimitFiberLoci
import Langlands.AlgebraicGeometry.AlgebraicSpace.LimitSchemeRepresentation
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_SubalgebraStages_nonempty_isLimit_cone
import Langlands.GroupScheme.CocycleFppfDescent
import Langlands.GroupScheme.GLFrame.EquivalenceProof

/-! # Spreading a torsor using its difference cocycle -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme
open Langlands.AlgebraicGeometry.AffineLimit
open Langlands.AlgebraicGeometry.EtaleEquivalenceRelation.Action.TargetLimit
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Ngo.Hitchin
namespace BunSpreading

section Approximation
variable {S W Z L H Y : Scheme.{u}} [IsAffine S] [IsAffine W]

set_option maxHeartbeats 2400000 in
open _root_.AlgebraicGeometry.SubalgebraStages in
private theorem stages (p : W ⟶ S) :
    ∃ (I : Type u) (_cat : SmallCategory I) (_cof : IsCofiltered I) (D : I ⥤ Scheme.{u})
      (t : D ⟶ (Functor.const I).obj S) (π : (Functor.const I).obj W ⟶ D),
      Nonempty (IsLimit (Cone.mk W π)) ∧ (∀ i, IsAffine (D.obj i)) ∧
      (∀ i, LocallyOfFiniteType (t.app i)) ∧ (∀ i, π.app i ≫ t.app i = p) := by
  classical
  let R : Type u := Γ(S, ⊤)
  let A : Type u := Γ(W, ⊤)
  let : Algebra R A := p.appTop.hom.toAlgebra
  let F : Finset A →o Subalgebra R A :=
    ⟨fun s ↦ Algebra.adjoin R (s : Set A), fun _ _ h ↦ Algebra.adjoin_mono h⟩
  have hF : ∀ a : A, ∃ s, a ∈ F s := fun a ↦ ⟨{a}, Algebra.subset_adjoin (by simp)⟩
  obtain ⟨hc⟩ :=
    P2MW.S_AlgebraicGeometry_SubalgebraStages_nonempty_isLimit_cone.LimBC.nonempty_isLimit_specCone F hF
  let t : specDiagram F ⟶ (Functor.const (Finset A)ᵒᵖ).obj S :=
    { app i := specHom F i.unop ≫ S.isoSpec.inv
      naturality i j r := by
        change specTrans F r.unop.le ≫ specHom F j.unop ≫ S.isoSpec.inv =
          (specHom F i.unop ≫ S.isoSpec.inv) ≫ 𝟙 S
        rw [← Category.assoc, specTrans_specHom, Category.comp_id] }
  let e : W ≅ (specCone F).pt := W.isoSpec
  let hlim := IsLimit.extendIso (s := specCone F) e.hom hc
  refine ⟨(Finset A)ᵒᵖ, inferInstance, inferInstance, specDiagram F, t,
    ((specCone F).extend e.hom).π, ⟨hlim⟩,
    fun i ↦ inferInstance, ?_, ?_⟩
  · intro i
    let : Algebra.FiniteType R (F i.unop) :=
      (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset _)
    change LocallyOfFiniteType (specHom F i.unop ≫ S.isoSpec.inv)
    have : LocallyOfFiniteType (specHom F i.unop) := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.2 inferInstance
    infer_instance
  · intro i
    change (W.isoSpec.hom ≫ specLeg F i.unop) ≫ specHom F i.unop ≫ S.isoSpec.inv = p
    rw [Category.assoc, ← Category.assoc (specLeg _ _), specLeg_specHom]
    change W.isoSpec.hom ≫ Spec.map p.appTop ≫ S.isoSpec.inv = p
    rw [← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

/-- Descend a scheme over an affine parameter to a finite type affine parameter. -/
private theorem schemeStage (p : W ⟶ S) (f : L ⟶ W)
    [QuasiCompact f] [QuasiSeparated f] [LocallyOfFinitePresentation f] :
    ∃ (V : Scheme.{u}) (v : V ⟶ S) (w : W ⟶ V) (Z : Scheme.{u}) (q : Z ⟶ V) (r : L ⟶ Z),
      IsAffine V ∧ LocallyOfFiniteType v ∧ w ≫ v = p ∧ QuasiCompact q ∧ QuasiSeparated q ∧
      LocallyOfFinitePresentation q ∧ IsPullback f r w q := by
  obtain ⟨I, hI, hco, D, t, π, ⟨hc⟩, ha, hl, hw⟩ := stages p
  have : QuasiCompact (Over.mk f).hom := inferInstanceAs (QuasiCompact f)
  have : QuasiSeparated (Over.mk f).hom := inferInstanceAs (QuasiSeparated f)
  have : LocallyOfFinitePresentation (Over.mk f).hom := inferInstanceAs (LocallyOfFinitePresentation f)
  obtain ⟨i, U, r, hfp, hqc, hqs, hpb⟩ :=
    Langlands.AlgebraicGeometry.AlgebraicSpace.exists_schemeModel_of_affineLimit D
      (Cone.mk W π) hc (Over.mk f)
  exact ⟨D.obj i, t.app i, π.app i, U.left, U.hom, r, ha i, hl i, hw i, hqc, hqs, hfp, hpb.flip⟩

/-- Spread a morphism over a fixed target, retaining its exact composite. -/
private theorem mapStage (p : W ⟶ S) (q : Z ⟶ S) [QuasiCompact q] [QuasiSeparated q]
    {l : L ⟶ W} {r : L ⟶ Z} (h : IsPullback l r p q) (s : Z ⟶ Y)
    (f : H ⟶ Y) [LocallyOfFinitePresentation f] (g : L ⟶ H) (hg : g ≫ f = r ≫ s) :
    ∃ (V : Scheme.{u}) (v : V ⟶ S) (w : W ⟶ V) (b : pullback v q ⟶ H)
      (d : L ⟶ pullback v q), IsAffine V ∧ LocallyOfFiniteType v ∧ w ≫ v = p ∧
      b ≫ f = pullback.snd v q ≫ s ∧ d ≫ b = g ∧ d ≫ pullback.snd v q = r ∧
      IsPullback l d w (pullback.fst v q) := by
  obtain ⟨I, hI, hco, D, t, π, ⟨hc⟩, ha, hl, hw⟩ := stages p
  have {i j : I} (a : i ⟶ j) : IsAffineHom (D.map a) := by infer_instance
  let c := Cone.mk W π
  let C := coneOfPullback D t q c p hw h
  obtain ⟨i, b, hb, hbf⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (diagram D t q) (comparison D t q ≫ (Functor.const I).map s) f C
    (isLimitConeOfPullback D t q c p hw h hc) g (by
      apply NatTrans.ext
      funext i
      simp only [C, NatTrans.comp_app, Functor.const_map_app, comparison,
        coneOfPullback_π_snd_assoc, hg])
  have hd : C.π.app i ≫ pullback.snd (t.app i) q = r :=
    coneOfPullback_π_snd D t q c p hw h i
  refine ⟨D.obj i, t.app i, π.app i, b, C.π.app i, ha i, hl i, hw i, hbf, hb, hd, ?_⟩
  exact (IsPullback.of_right (by rw [hd, hw]; exact h.flip)
    (coneOfPullback_π_fst D t q c p hw h i) (IsPullback.of_hasPullback (t.app i) q).flip).flip

/-- Equality after extension to the original parameter holds at a finite stage. -/
private theorem eqStage (p : W ⟶ S) (q : Z ⟶ S) [QuasiCompact q]
    (f : H ⟶ Y) [LocallyOfFiniteType f] (a b : Z ⟶ H) (hab : a ≫ f = b ≫ f)
    (h : pullback.snd p q ≫ a = pullback.snd p q ≫ b) :
    ∃ (V : Scheme.{u}) (v : V ⟶ S) (w : W ⟶ V), IsAffine V ∧ LocallyOfFiniteType v ∧
      w ≫ v = p ∧ pullback.snd v q ≫ a = pullback.snd v q ≫ b := by
  obtain ⟨I, hI, hco, D, t, π, ⟨hc⟩, ha, hl, hw⟩ := stages p
  have {i j : I} (r : i ⟶ j) : IsAffineHom (D.map r) := by infer_instance
  let c := Cone.mk W π
  obtain ⟨i⟩ := IsCofiltered.nonempty (C := I)
  obtain ⟨j, r, hr⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (diagram D t q) (comparison D t q ≫ (Functor.const I).map (a ≫ f)) f
    (cone D t q c p hw) (isLimitCone D t q c p hw hc)
    (pullback.snd (t.app i) q ≫ a) (pullback.snd (t.app i) q ≫ b)
    (by simp [comparison]) (by simp [comparison, hab]) (by simpa only [cone_π_snd_assoc] using h)
  exact ⟨D.obj j, t.app j, π.app j, ha j, hl j, hw j, by simpa only [diagram_map_snd_assoc] using hr⟩

open Langlands.AlgebraicGeometry.SchemeLimitModel.Geometry
open Langlands.AlgebraicGeometry.SchemeFiberGeometry

/-- After flatness descends, surjectivity is detected by the open image. -/
private theorem fppfStage (p : W ⟶ S) (b : Y ⟶ S) [QuasiCompact b]
    (f : Z ⟶ Y) [QuasiCompact f] [QuasiSeparated f] [LocallyOfFinitePresentation f]
    (hf : Flat (baseChangeMap (f ≫ b) b f rfl p))
    (hs : Surjective (baseChangeMap (f ≫ b) b f rfl p)) :
    ∃ (V : Scheme.{u}) (v : V ⟶ S) (w : W ⟶ V), IsAffine V ∧ LocallyOfFiniteType v ∧
      w ≫ v = p ∧ Flat (baseChangeMap (f ≫ b) b f rfl v) ∧
      Surjective (baseChangeMap (f ≫ b) b f rfl v) := by
  obtain ⟨I, hI, hco, D, t, π, ⟨hc⟩, ha, hl, hw⟩ := stages p
  have {i j : I} (r : i ⟶ j) : IsAffineHom (D.map r) := by infer_instance
  let c := Cone.mk W π
  obtain ⟨i, hi⟩ := (relativeFlatDescent D t (f ≫ b) b f rfl c hc p hw).mp hf
  let fi := baseChangeMap (f ≫ b) b f rfl (t.app i)
  have : LocallyOfFinitePresentation fi := MorphismProperty.of_isPullback
    (P := @LocallyOfFinitePresentation) (baseChangeMap_isPullback (f ≫ b) b f rfl (t.app i)).flip
    inferInstance
  let U : ((diagram D t b).obj i).Opens := ⟨Set.range fi, fi.isOpenMap.isOpen_range⟩
  have full : (cone D t b c p hw).π.app i ⁻¹ᵁ U = ⊤ := by
    apply SetLike.coe_injective
    change _ ⁻¹' Set.range fi = Set.univ
    rw [← nonemptyFiberLocus_eq_range, ← nonemptyFiberLocus_cone (f ≫ b) b f rfl D t c p hw i,
      nonemptyFiberLocus_eq_range]
    exact Set.range_eq_univ.mpr hs.surj
  obtain ⟨j, r, hj⟩ := exists_map_eq_top (diagram D t b) (cone D t b c p hw)
    (isLimitCone D t b c p hw hc) U full
  have sq := morphismDiagram_cartesian (f ≫ b) b f rfl D t r
  refine ⟨D.obj j, t.app j, π.app j, ha j, hl j, hw j,
    MorphismProperty.of_isPullback (P := @Flat) sq.flip hi, ?_⟩
  rw [surjective_iff, ← Set.range_eq_univ, ← nonemptyFiberLocus_eq_range,
    nonemptyFiberLocus_baseChange sq.flip, nonemptyFiberLocus_eq_range]
  exact congrArg SetLike.coe hj

end Approximation

section Models

variable {B : Scheme.{u}} {X : Over B} {W V T : Over B}

private abbrev fm (X : Over B) (p : W ⟶ V) := ((Over.pullback X.hom).map p).left

@[reassoc]
private lemma fm_comp (X : Over B) (w : W ⟶ T) (v : T ⟶ V) :
    fm X w ≫ fm X v = fm X (w ≫ v) := by
  rw [fm, fm, fm, Functor.map_comp, Over.comp_left]

@[reassoc]
private lemma fm_snd (X : Over B) (p : W ⟶ V) :
    fm X p ≫ (family X V).hom = (family X W).hom := Over.w _

private lemma modelPB {p : W ⟶ V} {U : Over (family X W).left} {A : Over (family X V).left}
    {d : U.left ⟶ A.left} (h : IsPullback d U.hom A.hom (fm X p)) :
    IsPullback (U.hom ≫ projection X W) d p.left (A.hom ≫ projection X V) :=
  (h.paste_vert (family_isPullback X p)).flip

private lemma property_iff (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {p : W ⟶ V} {U : Over (family X W).left} {A : Over (family X V).left}
    {d : U.left ⟶ A.left} (h : IsPullback d U.hom A.hom (fm X p)) :
    P U.hom ↔ P (baseChangeMap (A.hom ≫ projection X V) (projection X V) A.hom rfl p.left) := by
  let e := (modelPB h).isoPullback
  let i := (family_isPullback X p).flip.isoPullback
  have eq : e.hom ≫ baseChangeMap (A.hom ≫ projection X V) (projection X V) A.hom rfl p.left =
      U.hom ≫ i.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, baseChangeMap_fst, (modelPB h).isoPullback_hom_fst,
        Category.assoc, (family_isPullback X p).flip.isoPullback_hom_fst]
    · rw [Category.assoc, baseChangeMap_snd, (modelPB h).isoPullback_hom_snd_assoc,
        Category.assoc, (family_isPullback X p).flip.isoPullback_hom_snd, h.w]
  rw [← P.cancel_left_of_respectsIso e.hom, eq, P.cancel_right_of_respectsIso]

private theorem refineModel {p : W ⟶ V} {U : Over (family X W).left}
    {A : Over (family X V).left} {d : U.left ⟶ A.left}
    (h : IsPullback d U.hom A.hom (fm X p)) (v : T ⟶ V) (w : W ⟶ T) (hw : w ≫ v = p) :
    ∃ (C : Over (family X T).left) (e : C.left ⟶ A.left) (r : U.left ⟶ C.left),
      IsPullback e C.hom A.hom (fm X v) ∧ IsPullback r U.hom C.hom (fm X w) ∧ r ≫ e = d := by
  let C := (Over.pullback (fm X v)).obj A
  let e := pullback.fst A.hom (fm X v)
  have hc : IsPullback e C.hom A.hom (fm X v) := IsPullback.of_hasPullback _ _
  have he : d ≫ A.hom = (U.hom ≫ fm X w) ≫ fm X v := by
    rw [Category.assoc, fm_comp, hw, h.w]
  let r := hc.lift d (U.hom ≫ fm X w) he
  have hr : r ≫ e = d := hc.lift_fst _ _ _
  refine ⟨C, e, r, hc, ?_, hr⟩
  exact IsPullback.of_right (by rw [hr, fm_comp, hw]; exact h) (hc.lift_snd _ _ _) hc

variable [IsAffine B] [IsLocallyNoetherian B] [IsSeparated X.hom]
  [QuasiCompact X.hom] [LocallyOfFiniteType X.hom] [IsAffine W.left]

/-- Spread the underlying scheme and the map to the fixed scheme `X`. -/
private theorem mapModel (U : Over (family X W).left)
    [QuasiCompact U.hom] [QuasiSeparated U.hom] [LocallyOfFinitePresentation U.hom] :
    ∃ (V : Over B) (p : W ⟶ V) (A : Over (family X V).left) (d : U.left ⟶ A.left),
      IsAffine V.left ∧ LocallyOfFiniteType V.hom ∧ QuasiCompact A.hom ∧ QuasiSeparated A.hom ∧
      LocallyOfFinitePresentation A.hom ∧ IsPullback d U.hom A.hom (fm X p) := by
  obtain ⟨S, s, w, Z, q, r, ha, hl, hw, hqc, hqs, hfp, hpb⟩ :=
    schemeStage W.hom (U.hom ≫ projection X W)
  have hg : (U.hom ≫ (family X W).hom) ≫ X.hom = r ≫ q ≫ s := by
    rw [← Category.assoc r, ← hpb.w, Category.assoc, Category.assoc _ w, hw, Category.assoc]
    exact congrArg (U.hom ≫ ·) (pullback.condition (f := W.hom) (g := X.hom)).symm
  obtain ⟨T, v, w', b, d, ha', hl', hw', hb, hd, -, hs⟩ :=
    mapStage w q hpb (q ≫ s) X.hom _ hg
  let V : Over B := Over.mk (v ≫ s)
  let p : W ⟶ V := Over.homMk w' (by change w' ≫ v ≫ s = _; rw [← Category.assoc, hw', hw])
  let a : pullback v q ⟶ (family X V).left := pullback.lift (pullback.fst v q) b (by
    change pullback.fst v q ≫ v ≫ s = b ≫ X.hom
    rw [hb, pullback.condition_assoc])
  have h₁ : a ≫ projection X V = pullback.fst v q := pullback.lift_fst _ _ _
  have h₂ : a ≫ (family X V).hom = b := pullback.lift_snd _ _ _
  have he : d ≫ a = U.hom ≫ fm X p := by
    apply (IsPullback.of_hasPullback V.hom X.hom).hom_ext
    · change (d ≫ a) ≫ projection X V = (U.hom ≫ fm X p) ≫ projection X V
      rw [Category.assoc, h₁, Category.assoc, (family_isPullback X p).w, ← Category.assoc]
      exact hs.w.symm
    · change (d ≫ a) ≫ (family X V).hom = (U.hom ≫ fm X p) ≫ (family X V).hom
      rw [Category.assoc, h₂, hd, Category.assoc, fm_snd]
  have : LocallyOfFiniteType V.hom := inferInstanceAs (LocallyOfFiniteType (v ≫ s))
  have : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian V.hom
  have : IsLocallyNoetherian (family X V).left :=
    LocallyOfFiniteType.isLocallyNoetherian (projection X V)
  have : QuasiCompact (a ≫ projection X V) := by rw [h₁]; infer_instance
  have : QuasiSeparated (a ≫ projection X V) := by rw [h₁]; infer_instance
  have : LocallyOfFiniteType (a ≫ projection X V) := by rw [h₁]; infer_instance
  have : LocallyOfFiniteType a := locallyOfFiniteType_of_comp a (projection X V)
  exact ⟨V, p, Over.mk a, d, ha', inferInstance, QuasiCompact.of_comp a (projection X V),
    QuasiSeparated.of_comp a (projection X V), inferInstanceAs (LocallyOfFinitePresentation a),
    IsPullback.of_bot (by
      change IsPullback d _ (a ≫ projection X V) _
      rw [h₁]
      exact hs.flip) he (family_isPullback X p)⟩

/-- The cover itself can be taken fppf. -/
private theorem coverModel (U : Over (family X W).left)
    [QuasiCompact U.hom] [QuasiSeparated U.hom] [LocallyOfFinitePresentation U.hom]
    [Flat U.hom] [Surjective U.hom] :
    ∃ (V : Over B) (p : W ⟶ V) (A : Over (family X V).left) (d : U.left ⟶ A.left),
      IsAffine V.left ∧ LocallyOfFiniteType V.hom ∧ QuasiCompact A.hom ∧ QuasiSeparated A.hom ∧
      LocallyOfFinitePresentation A.hom ∧ Flat A.hom ∧ Surjective A.hom ∧
      IsPullback d U.hom A.hom (fm X p) := by
  obtain ⟨V, p, A, d, ha, hl, hqc, hqs, hfp, h⟩ := mapModel (X := X) (W := W) U
  obtain ⟨T, v, w, ha', hl', hw, hf, hs⟩ := fppfStage p.left (projection X V) A.hom
    ((property_iff @Flat h).mp inferInstance) ((property_iff @Surjective h).mp inferInstance)
  let V' : Over B := Over.mk (v ≫ V.hom)
  let v' : V' ⟶ V := Over.homMk v
  let w' : W ⟶ V' := Over.homMk w (by
    change w ≫ v ≫ V.hom = _
    rw [← Category.assoc, hw, Over.w])
  obtain ⟨C, e, r, he, hr, -⟩ := refineModel h v' w' (Over.OverMorphism.ext hw)
  exact ⟨V', w', C, r, ha', inferInstanceAs (LocallyOfFiniteType (v ≫ V.hom)),
    MorphismProperty.of_isPullback (P := @QuasiCompact) he hqc,
    MorphismProperty.of_isPullback (P := @QuasiSeparated) he hqs,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) he hfp,
    (property_iff @Flat he).mpr hf, (property_iff @Surjective he).mpr hs, hr⟩

end Models

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.AlgebraicGeometry.Deformation.AffineOpenQuotientSections.Reduction
  (productMap productMap_isPullback product_isPullback)
open Langlands.AlgebraicGeometry.GroupSchemeShear

section Cochains

variable {B : Scheme.{u}} {X W V : Over B} {G : GroupScheme X.left}
  {U Z' : Over (family X W).left} {A Z : Over (family X V).left}
  {p : W ⟶ V} {d : U.left ⟶ A.left}

/-- View a map over a change of parameters as a map over the fixed scheme. -/
private def along (p : W ⟶ V) (t : Z'.left ⟶ Z.left)
    (ht : t ≫ Z.hom = Z'.hom ≫ fm X p) :
    (Over.map (family X W).hom).obj Z' ⟶ (Over.map (family X V).hom).obj Z :=
  Over.homMk t (by
    change t ≫ Z.hom ≫ (family X V).hom = Z'.hom ≫ (family X W).hom
    rw [← Category.assoc, ht, Category.assoc, fm_snd])

private abbrev Cochain (G : GroupScheme X.left) (A : Over (family X V).left) :=
  (Over.map (family X V).hom).obj (A ⊗ A) ⟶ G.X

private def value (θ : Cochain G A) (a b : Z ⟶ A) :
    (Over.map (family X V).hom).obj Z ⟶ G.X :=
  (Over.map (family X V).hom).map (lift a b) ≫ θ

private lemma value_comp (θ : Cochain G A) {Y : Over (family X V).left}
    (s : Y ⟶ Z) (a b : Z ⟶ A) :
    (Over.map (family X V).hom).map s ≫ value θ a b = value θ (s ≫ a) (s ≫ b) := by
  rw [value, value, ← Category.assoc, ← Functor.map_comp, comp_lift]

private lemma value_along (h : IsPullback d U.hom A.hom (fm X p))
    {θ : Cochain G A} {ω : Cochain G U}
    (he : productMap d d _ h.w h.w ≫ θ.left = ω.left)
    (t : Z'.left ⟶ Z.left) (ht : t ≫ Z.hom = Z'.hom ≫ fm X p)
    (a b : Z ⟶ A) (a' b' : Z' ⟶ U) (ha : t ≫ a.left = a'.left ≫ d)
    (hb : t ≫ b.left = b'.left ≫ d) :
    along p t ht ≫ value θ a b = value ω a' b' := by
  have hpair : t ≫ (lift a b).left = (lift a' b').left ≫ productMap d d _ h.w h.w := by
    apply productMap_ext
    · rw [Category.assoc, Category.assoc, productMap_fst, ← Category.assoc (lift a' b').left]
      simpa only [← Over.comp_left, lift_fst] using ha
    · rw [Category.assoc, Category.assoc, productMap_snd, ← Category.assoc (lift a' b').left]
      simpa only [← Over.comp_left, lift_snd] using hb
  apply Over.OverMorphism.ext
  change t ≫ (lift a b).left ≫ θ.left = (lift a' b').left ≫ ω.left
  rw [← Category.assoc, hpair, Category.assoc, he]

private def cochainOf (ξ : Cocycle (familyGroup X G V) A) : Cochain G A :=
  baseChangePointsEquiv (family X V).hom G (A ⊗ A) (ξ.toFun (fst A A) (snd A A))

private lemma value_cochainOf (ξ : Cocycle (familyGroup X G V) A) (a b : Z ⟶ A) :
    value (cochainOf ξ) a b = baseChangePointsEquiv (family X V).hom G Z (ξ.toFun a b) := by
  rw [value, cochainOf, ← baseChangePointsEquiv_naturality, ← ξ.naturality, lift_fst, lift_snd]

private abbrev Triple {S : Scheme.{u}} (A : Over S) := A ⊗ (A ⊗ A)
private abbrev firstPt {S : Scheme.{u}} (A : Over S) : Triple A ⟶ A := fst A (A ⊗ A)
private abbrev secondPt {S : Scheme.{u}} (A : Over S) : Triple A ⟶ A :=
  snd A (A ⊗ A) ≫ fst A A
private abbrev thirdPt {S : Scheme.{u}} (A : Over S) : Triple A ⟶ A :=
  snd A (A ⊗ A) ≫ snd A A

/-- The two sides of the identity on the triple overlap. -/
private def direct (θ : Cochain G A) := value θ (firstPt A) (thirdPt A)
private def viaMiddle (θ : Cochain G A) :=
  value θ (firstPt A) (secondPt A) * value θ (secondPt A) (thirdPt A)

private lemma direct_eq (ξ : Cocycle (familyGroup X G V) A) :
    direct (cochainOf ξ) = viaMiddle (cochainOf ξ) := by
  simp only [direct, viaMiddle, value_cochainOf, ξ.cocycle (firstPt A) (secondPt A) (thirdPt A),
    map_mul]

private def cocycleOf (θ : Cochain G A) (hθ : direct θ = viaMiddle θ) :
    Cocycle (familyGroup X G V) A where
  toFun {Z} a b := (baseChangePointsEquiv (family X V).hom G Z).symm (value θ a b)
  naturality {Z Z'} t a b := by
    apply (baseChangePointsEquiv (family X V).hom G Z').injective
    rw [baseChangePointsEquiv_naturality, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      value_comp]
  cocycle {Z} a b c := by
    apply (baseChangePointsEquiv (family X V).hom G Z).injective
    simp only [map_mul, MulEquiv.apply_symm_apply]
    have e := congrArg ((Over.map (family X V).hom).map (lift a (lift b c)) ≫ ·) hθ
    simpa only [direct, viaMiddle, MonObj.comp_mul, value_comp, firstPt, secondPt, thirdPt,
      lift_fst, lift_snd, lift_snd_assoc] using e

private def tripleMap (h : IsPullback d U.hom A.hom (fm X p)) : (Triple U).left ⟶ (Triple A).left :=
  productMap d (productMap d d _ h.w h.w) _ h.w (productMap_isPullback h h).w

private lemma triplePB (h : IsPullback d U.hom A.hom (fm X p)) :
    IsPullback (tripleMap h) (Triple U).hom (Triple A).hom (fm X p) :=
  productMap_isPullback h (productMap_isPullback h h)

private lemma triple_along (h : IsPullback d U.hom A.hom (fm X p))
    {θ : Cochain G A} {ω : Cochain G U}
    (he : productMap d d _ h.w h.w ≫ θ.left = ω.left) :
    tripleMap h ≫ (direct θ).left = (direct ω).left ∧
    tripleMap h ≫ (viaMiddle θ).left = (viaMiddle ω).left := by
  have h₁ : tripleMap h ≫ (firstPt A).left = (firstPt U).left ≫ d := productMap_fst ..
  have h₂ : tripleMap h ≫ (secondPt A).left = (secondPt U).left ≫ d := by
    simp only [tripleMap, secondPt, Over.comp_left, productMap_snd_assoc, productMap_fst,
      Category.assoc]
  have h₃ : tripleMap h ≫ (thirdPt A).left = (thirdPt U).left ≫ d := by
    simp only [tripleMap, thirdPt, Over.comp_left, productMap_snd_assoc, productMap_snd,
      Category.assoc]
  have hv := value_along h he (tripleMap h) (triplePB h).w
  constructor
  · exact congrArg (fun f ↦ f.left) (hv _ _ _ _ h₁ h₃)
  · have e : along p (tripleMap h) (triplePB h).w ≫ viaMiddle θ = viaMiddle ω := by
      rw [viaMiddle, viaMiddle, MonObj.comp_mul, hv _ _ _ _ h₁ h₂, hv _ _ _ _ h₂ h₃]
    exact congrArg (fun f ↦ f.left) e

end Cochains

section Descent

variable {B : Scheme.{u}} {X W V T : Over B} {G : GroupScheme X.left}
  {U : Over (family X W).left} {A : Over (family X V).left}
  {C : Over (family X T).left} {p : W ⟶ V} {d : U.left ⟶ A.left}

private lemma pair_comp {v : T ⟶ V} {w : W ⟶ T} {e : C.left ⟶ A.left} {r : U.left ⟶ C.left}
    (h : IsPullback d U.hom A.hom (fm X p)) (he : IsPullback e C.hom A.hom (fm X v))
    (hr : IsPullback r U.hom C.hom (fm X w)) (hre : r ≫ e = d) :
    productMap r r _ hr.w hr.w ≫ productMap e e _ he.w he.w = productMap d d _ h.w h.w := by
  apply productMap_ext
  · rw [Category.assoc, productMap_fst, productMap_fst_assoc, hre, productMap_fst]
  · rw [Category.assoc, productMap_snd, productMap_snd_assoc, hre, productMap_snd]

private lemma qc_tensor {S : Scheme.{u}} (A C : Over S) [QuasiCompact A.hom]
    [QuasiCompact C.hom] : QuasiCompact (A ⊗ C).hom := by
  change QuasiCompact (pullback.fst A.hom C.hom ≫ A.hom)
  infer_instance

variable [QuasiCompact X.hom] [IsSeparated X.hom] [Smooth G.X.hom] [IsAffine W.left]
  [IsAffine V.left] [LocallyOfFiniteType V.hom] [QuasiCompact A.hom] [QuasiSeparated A.hom]
  [LocallyOfFinitePresentation A.hom] [Flat A.hom] [Surjective A.hom]

/-- Descend the difference map to the double overlap of a refined cover. -/
private theorem spreadCochain (h : IsPullback d U.hom A.hom (fm X p)) (ω : Cochain G U) :
    ∃ (T : Over B) (w : W ⟶ T) (C : Over (family X T).left) (r : U.left ⟶ C.left)
      (hr : IsPullback r U.hom C.hom (fm X w)) (θ : Cochain G C),
      IsAffine T.left ∧ LocallyOfFiniteType T.hom ∧ QuasiCompact C.hom ∧ QuasiSeparated C.hom ∧
      LocallyOfFinitePresentation C.hom ∧ Flat C.hom ∧ Surjective C.hom ∧
      productMap r r _ hr.w hr.w ≫ θ.left = ω.left := by
  have : QuasiCompact (A ⊗ A).hom := qc_tensor A A
  have : QuasiSeparated (A ⊗ A).hom := by
    change QuasiSeparated (pullback.fst A.hom A.hom ≫ A.hom)
    infer_instance
  let q := (A ⊗ A).hom ≫ projection X V
  have h₂ := productMap_isPullback h h
  have hg : ω.left ≫ G.X.hom = productMap d d _ h.w h.w ≫ (A ⊗ A).hom ≫ (family X V).hom := by
    rw [← Category.assoc (productMap d d _ h.w h.w), h₂.w, Category.assoc, fm_snd]
    exact Over.w ω
  obtain ⟨T, v, w, b, l, ha, hl, hw, hb, hlb, hls, hs⟩ :=
    mapStage p.left q (modelPB h₂) ((A ⊗ A).hom ≫ (family X V).hom) G.X.hom ω.left hg
  let T' : Over B := Over.mk (v ≫ V.hom)
  let v' : T' ⟶ V := Over.homMk v
  let w' : W ⟶ T' := Over.homMk w (by
    change w ≫ v ≫ V.hom = _
    rw [← Category.assoc, hw, Over.w])
  obtain ⟨C, e, r, he, hr, hre⟩ := refineModel h v' w' (Over.OverMorphism.ext hw)
  have he₂ := productMap_isPullback he he
  have hr₂ := productMap_isPullback hr hr
  have sq := modelPB he₂
  have hf : sq.isoPullback.hom ≫ pullback.fst v q = (C ⊗ C).hom ≫ projection X T' :=
    sq.isoPullback_hom_fst
  have hsn : sq.isoPullback.hom ≫ pullback.snd v q = productMap e e _ he.w he.w :=
    sq.isoPullback_hom_snd
  let θ : Cochain G C := Over.homMk (sq.isoPullback.hom ≫ b) (by
    change (sq.isoPullback.hom ≫ b) ≫ G.X.hom = (C ⊗ C).hom ≫ (family X T').hom
    rw [Category.assoc, hb, ← Category.assoc, hsn, ← Category.assoc, he₂.w, Category.assoc,
      fm_snd])
  have hl' : productMap r r _ hr.w hr.w ≫ sq.isoPullback.hom = l := by
    apply pullback.hom_ext (f := v) (g := q)
    · rw [Category.assoc, hf]
      exact (modelPB hr₂).w.symm.trans hs.w
    · rw [Category.assoc, hsn, hls, pair_comp h he hr hre]
  refine ⟨T', w', C, r, hr, θ, ha, inferInstanceAs (LocallyOfFiniteType (v ≫ V.hom)),
    MorphismProperty.of_isPullback (P := @QuasiCompact) he inferInstance,
    MorphismProperty.of_isPullback (P := @QuasiSeparated) he inferInstance,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) he inferInstance,
    MorphismProperty.of_isPullback (P := @Flat) he inferInstance,
    MorphismProperty.of_isPullback (P := @Surjective) he inferInstance, ?_⟩
  change productMap r r _ hr.w hr.w ≫ sq.isoPullback.hom ≫ b = ω.left
  rw [← Category.assoc, hl', hlb]

omit [IsSeparated X.hom] [QuasiSeparated A.hom] in
/-- Spread the one equation on the triple overlap, keeping the map already obtained. -/
private theorem spreadLaw (h : IsPullback d U.hom A.hom (fm X p))
    (θ : Cochain G A) (ω : Cochain G U) (heq : productMap d d _ h.w h.w ≫ θ.left = ω.left)
    (hω : direct ω = viaMiddle ω) :
    ∃ (T : Over B) (w : W ⟶ T) (C : Over (family X T).left) (r : U.left ⟶ C.left)
      (hr : IsPullback r U.hom C.hom (fm X w)) (φ : Cochain G C),
      LocallyOfFiniteType T.hom ∧ LocallyOfFinitePresentation C.hom ∧ Flat C.hom ∧
      Surjective C.hom ∧ productMap r r _ hr.w hr.w ≫ φ.left = ω.left ∧ direct φ = viaMiddle φ := by
  have : QuasiCompact (A ⊗ A).hom := qc_tensor A A
  have : QuasiCompact (Triple A).hom := qc_tensor A (A ⊗ A)
  have sq := modelPB (triplePB h)
  obtain ⟨h₁, h₂⟩ := triple_along h heq
  have e : tripleMap h ≫ (direct θ).left = tripleMap h ≫ (viaMiddle θ).left := by
    rw [h₁, h₂, hω]
  let q := (Triple A).hom ≫ projection X V
  have eq : pullback.snd p.left q ≫ (direct θ).left = pullback.snd p.left q ≫ (viaMiddle θ).left := by
    have es : sq.isoPullback.inv ≫ tripleMap h = pullback.snd p.left q := sq.isoPullback_inv_snd
    rw [← es, Category.assoc, Category.assoc, e]
  obtain ⟨T, v, w, _, hl, hw, hv⟩ := eqStage p.left q G.X.hom (direct θ).left (viaMiddle θ).left
    (by rw [Over.w, Over.w]) eq
  let T' : Over B := Over.mk (v ≫ V.hom)
  let v' : T' ⟶ V := Over.homMk v
  let w' : W ⟶ T' := Over.homMk w (by
    change w ≫ v ≫ V.hom = _
    rw [← Category.assoc, hw, Over.w])
  obtain ⟨C, e, r, he, hr, hre⟩ := refineModel h v' w' (Over.OverMorphism.ext hw)
  let φ := along v' _ (productMap_isPullback he he).w ≫ θ
  have heφ : productMap e e _ he.w he.w ≫ θ.left = φ.left := rfl
  refine ⟨T', w', C, r, hr, φ, inferInstanceAs (LocallyOfFiniteType (v ≫ V.hom)),
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) he inferInstance,
    MorphismProperty.of_isPullback (P := @Flat) he inferInstance,
    MorphismProperty.of_isPullback (P := @Surjective) he inferInstance, ?_, ?_⟩
  · rw [← heφ, ← Category.assoc, pair_comp h he hr hre, heq]
  · obtain ⟨h₁', h₂'⟩ := triple_along he heφ
    have sq' := modelPB (triplePB he)
    have es : sq'.isoPullback.hom ≫ pullback.snd v q = tripleMap he := sq'.isoPullback_hom_snd
    apply Over.OverMorphism.ext
    rw [← h₁', ← h₂', ← es, Category.assoc, Category.assoc, hv]

end Descent

section Comparison

variable {B : Scheme.{u}} {X W V : Over B} {G : GroupScheme X.left}
  {A : Over (family X V).left} {p : W ⟶ V} (P : Bun X G W) {d : P.X.left ⟶ A.left}

private def difference : Cocycle (familyGroup X G W) P.X :=
  torsorCocycle P.isIso_leftSMul (𝟙 P.X)

private lemma difference_smul {Z : Over (family X W).left}
    (g : Z ⟶ (familyGroup X G W).X) (x : Z ⟶ P.X) :
    (difference P).toFun (g • x) x = g := by
  change torsorDiff P.isIso_leftSMul (x ≫ 𝟙 P.X) ((g • x) ≫ 𝟙 P.X) = g
  rw [Category.comp_id, Category.comp_id]
  exact (eq_torsorDiff P.isIso_leftSMul rfl).symm

/-- Identify the value on a translated pair with the image of the translating group point. -/
private lemma translatedPair (h : IsPullback d P.X.hom A.hom (fm X p))
    (θ : Cochain G A) (hθ : direct θ = viaMiddle θ)
    (he : productMap d d _ h.w h.w ≫ θ.left = (cochainOf (difference P)).left)
    {Z : Over (family X W).left} (g : Z ⟶ (familyGroup X G W).X) (x : Z ⟶ P.X) :
    (cocycleOf θ hθ).toFun ((Over.map (fm X p)).map (g • x) ≫ Over.homMk d h.w)
        ((Over.map (fm X p)).map x ≫ Over.homMk d h.w) =
      baseChangePointsEquiv (fm X p) (familyGroup X G V) Z
        (g ≫ (FppfTorsor.groupComparison G ((Over.pullback X.hom).map p)).inv.hom.hom) := by
  let Z' := (Over.map (fm X p)).obj Z
  let a : Z' ⟶ A := (Over.map (fm X p)).map (g • x) ≫ Over.homMk d h.w
  let b : Z' ⟶ A := (Over.map (fm X p)).map x ≫ Over.homMk d h.w
  have ht : 𝟙 Z.left ≫ Z'.hom = Z.hom ≫ fm X p := Category.id_comp _
  have hv := value_along h he (𝟙 Z.left) ht a b (g • x) x (Category.id_comp _) (Category.id_comp _)
  rw [value_cochainOf, difference_smul] at hv
  have hval : (value θ a b).left = (baseChangePointsEquiv (family X W).hom G Z g).left := by
    have he' : 𝟙 Z.left ≫ (value θ a b).left = (baseChangePointsEquiv (family X W).hom G Z g).left :=
      congrArg (fun f ↦ f.left) hv
    rwa [Category.id_comp] at he'
  apply (baseChangePointsEquiv (family X V).hom G Z').injective
  have hcancel := (baseChangePointsEquiv (family X V).hom G Z').apply_symm_apply (value θ a b)
  refine hcancel.trans ?_
  apply Over.OverMorphism.ext
  refine hval.trans ?_
  simp only [baseChangePointsEquiv_left, Over.comp_left, Category.assoc,
    FppfTorsor.groupComparison, Langlands.GroupScheme.Descent.pullbackComparison_inv_fst]

private theorem compare (h : IsPullback d P.X.hom A.hom (fm X p))
    (θ : Cochain G A) (hθ : direct θ = viaMiddle θ)
    (he : productMap d d _ h.w h.w ≫ θ.left = (cochainOf (difference P)).left)
    (R : Bun X G V) (u : A ⟶ R.X)
    (hu : ∀ {Z : Over (family X V).left} (a b : Z ⟶ A),
      (cocycleOf θ hθ).toFun a b • (b ≫ u) = a ≫ u) :
    Nonempty (P ≅ (Bun.restrict X G p).obj R) := by
  let j : (Over.map (fm X p)).obj P.X ⟶ A := Over.homMk d h.w
  let e := FppfTorsor.groupComparison G ((Over.pullback X.hom).map p)
  let Q := (R.pullback (fm X p)).changeGroup e
  let ψ : P.X ⟶ Q.X := (R.pullbackPointsEquiv (fm X p) P.X).symm (j ≫ u)
  have hψ : ∀ {Z : Over (family X W).left} (g : Z ⟶ (familyGroup X G W).X)
      (x : Z ⟶ P.X), (g • x) ≫ ψ = g • (x ≫ ψ) := by
    intro Z g x
    apply (R.pullbackPointsEquiv (fm X p) Z).injective
    have hp : R.pullbackPointsEquiv (fm X p) P.X ψ = j ≫ u := Equiv.apply_symm_apply _ _
    rw [FppfTorsor.changeGroup_smul (R.pullback (fm X p)) e g (x ≫ ψ),
      FppfTorsor.pullbackPointsEquiv_smul R (fm X p) Z,
      FppfTorsor.pullbackPointsEquiv_naturality, FppfTorsor.pullbackPointsEquiv_naturality, hp]
    have he' := hu ((Over.map (fm X p)).map (g • x) ≫ j) ((Over.map (fm X p)).map x ≫ j)
    rw [translatedPair P h θ hθ he g x, Category.assoc, Category.assoc] at he'
    exact he'.symm
  have : IsIso ψ := FppfTorsor.isIso_of_equivariant P Q ψ hψ
  let f : P ⟶ Q := (⟨asIso ψ, hψ⟩ : FppfTorsor.Hom P Q)
  exact ⟨(Groupoid.isoEquivHom P Q).symm f⟩

end Comparison

end BunSpreading

open BunSpreading in
/-- Every torsor with affine parameters spreads to a locally finite type parameter. -/
theorem bunSpreading : BunSpreadingStatement.{u} := by
  intro k _ X _ _ _ G _ _ W _ P
  have : IsAffineHom P.X.hom := Bun.affine X G W P
  obtain ⟨V, p, A, d, ha, hl, hqc, hqs, hfp, hf, hs, h⟩ := coverModel (X := X) (W := W) P.X
  let ω := cochainOf (difference P)
  obtain ⟨T, w, C, r, hr, θ, ha', hl', hqc', hqs', hfp', hf', hs', hθ⟩ := spreadCochain h ω
  obtain ⟨V', p', A', d', hd', φ, hl'', hfp'', hf'', hs'', he', hφ⟩ :=
    spreadLaw hr θ ω hθ (direct_eq (difference P))
  have : IsAffineHom (familyGroup X G V').X.hom := by
    change IsAffineHom (pullback.snd G.X.hom (family X V').hom)
    exact isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback G.X.hom (family X V').hom) inferInstance
  have : Smooth (familyGroup X G V').X.hom := by
    change Smooth (pullback.snd G.X.hom (family X V').hom)
    infer_instance
  obtain ⟨R, u, hu⟩ := CocycleFppfDescent.exists_torsor (cocycleOf φ hφ)
  exact ⟨V', p', R, hl'', BunSpreading.compare P hd' φ hφ he' R u hu⟩

end Langlands.Ngo.Hitchin
