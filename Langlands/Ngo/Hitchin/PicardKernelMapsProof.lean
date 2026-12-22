import Langlands.Ngo.Hitchin.PicardKernelMaps
import Langlands.Ngo.Hitchin.PicardExtension
import Langlands.GroupScheme.SemidirectProduct
import Langlands.GroupScheme.TorsorProductMaps

/-! # Extension and forgetting on the unframed Picard groups -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Stacks
open Langlands.AlgebraicGeometry.AlgebraicSpace Langlands.GroupScheme.FppfTorsor
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Ngo.Hitchin
namespace UnframedPicardRepresentation

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {J K : CommGroupScheme X.left}
  (P : UnframedPicardRepresentation X J) (Q : UnframedPicardRepresentation X K)
  {S T : Over (Spec (.of k))}

theorem point_hom {F G : Bun X J.toGrp T} (a : F ⟶ G) : P.point F = P.point G := by
  have e := (bunStackEquivalence X J.toGrp T).functor.mapIso (asIso a)
  exact congrArg (fun z => (P.classify.app (op T) z).down) (Quotient.sound ⟨e⟩)

theorem point_restrict (f : S ⟶ T) (F : Bun X J.toGrp T) :
    P.point ((Bun.restrict X J.toGrp f).obj F) = f ≫ P.point F :=
  congrArg ULift.down (P.classify.naturality_apply f.op
    (classOf (F := bunStack X J.toGrp) ((bunStackEquivalence X J.toGrp T).functor.obj F)))

theorem point_product {F G : Bun X J.toGrp T} (D : ContractedProduct F G) :
    P.point D.Q = P.point F * P.point G := by
  obtain ⟨E, h⟩ := P.product T F G
  exact (P.point_hom (D.map E (𝟙 F) (𝟙 G))).trans h

theorem point_trivial [Flat ((baseChange (family X T).hom).obj J.toGrp).X.hom]
    [LocallyOfFinitePresentation ((baseChange (family X T).hom).obj J.toGrp).X.hom] :
    P.point (T := T) (FppfTorsor.trivial ((baseChange (family X T).hom).obj J.toGrp)) = 1 := by
  let H := (baseChange (family X T).hom).obj J.toGrp
  obtain ⟨D, h⟩ := P.product T (trivial H) (trivial H)
  let a : Along (𝟙 H) (trivial H) D.Q :=
    ⟨CategoryTheory.CartesianMonoidalCategory.lift (𝟙 H.X) 1 ≫ D.q, by
      intro W g x
      simp only [← Category.assoc, CategoryTheory.CartesianMonoidalCategory.comp_lift,
        Category.comp_id, MonObj.comp_one]
      exact D.smul_left g x 1⟩
  obtain ⟨v, _⟩ := (Along.id (trivial H)).compare a (𝟙 _)
  exact left_eq_mul.mp ((P.point_hom v).trans h)

private theorem rep_exists (x : (picardIsoClasses X J).obj (op T)) :
    ∃ F : Bun X J.toGrp T,
      classOf (F := bunStack X J.toGrp) ((bunStackEquivalence X J.toGrp T).functor.obj F) = x := by
  obtain ⟨F,rfl⟩ := Quotient.exists_rep x
  exact ⟨(bunStackEquivalence X J.toGrp T).inverse.obj F,
    Quotient.sound ⟨(bunStackEquivalence X J.toGrp T).counitIso.app F⟩⟩

/-- Check equality of two arrows after locally realizing a point by a bundle. -/
theorem local_ext {V : Over (Spec (.of k))} (x : T ⟶ P.group.X) {a b : T ⟶ V}
    (h : ∀ (S : Over (Spec (.of k))) (f : S ⟶ T) (F : Bun X J.toGrp S),
      P.point F = f ≫ x → f ≫ a = f ≫ b) : a = b := by
  let := P.locallySurjective
  have hm := P.locallySurjective.imageSieve_mem (U := T) (ULift.up.{u+1} x : ((schemeYoneda _).obj P.group.X).obj (op T))
  have hs := (isSheaf_iff_isSheaf_of_type _ _).mp (((schemeSheaf _).obj V).property)
  suffices (ULift.up.{u+1} a) = ULift.up b from congrArg ULift.down this
  refine (hs _ hm).isSeparatedFor.ext ?_
  intro S f hf
  obtain ⟨q,hq⟩ := hf
  obtain ⟨F,rfl⟩ := rep_exists q
  exact congrArg ULift.up (h S f F (congrArg ULift.down hq))

variable (j : J ⟶ K)

abbrev Extends (F : Bun X J.toGrp T) (G : Bun X K.toGrp T) :=
  Along ((baseChange (family X T).hom).map (CommGroupScheme.groupHom j)) F G

def restrictAlong (f : S ⟶ T) {F : Bun X J.toGrp T} {G : Bun X K.toGrp T} (a : Extends j F G) :
    Extends j ((Bun.restrict X J.toGrp f).obj F) ((Bun.restrict X K.toGrp f).obj G) := by
  let b := (Over.pullback X.hom).map f
  let φ := CommGroupScheme.groupHom j
  refine (a.pullback b.left).changeGroup (groupComparison J.toGrp b) (groupComparison K.toGrp b)
    ((baseChange (family X S).hom).map φ) ?_
  rw [Iso.inv_comp_eq, ← Category.assoc,
    ← Descent.pullbackComparison_naturality (family X T).hom b.left (family X S).hom (Over.w b) φ,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable [IsAffineHom J.X.hom] [IsAffineHom K.X.hom] [Smooth K.X.hom]

theorem exists_extension (F : Bun X J.toGrp T) : ∃ G : Bun X K.toGrp T, Nonempty (Extends j F G) := by
  let b := (family X T).hom
  let H := (baseChange b).obj J.toGrp
  let G := (baseChange b).obj K.toGrp
  have : IsAffineHom H.X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom)
    J.X.hom b ‹IsAffineHom J.X.hom›
  have : IsAffineHom G.X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom)
    K.X.hom b ‹IsAffineHom K.X.hom›
  have : Smooth G.X.hom := MorphismProperty.pullback_snd (P := @Smooth) K.X.hom b ‹Smooth K.X.hom›
  exact Along.exists_extension (H := H) (G := G) twistedTorsorStatement
    ((baseChange b).map (CommGroupScheme.groupHom j)) F

private def onBundle (F : Bun X J.toGrp T) := Q.point (exists_extension j F).choose

private theorem onBundle_eq {F : Bun X J.toGrp T} {G : Bun X K.toGrp T} (a : Extends j F G) :
    Q.onBundle j F = Q.point G := by
  obtain ⟨b⟩ := (exists_extension j F).choose_spec
  have : Smooth ((baseChange (family X T).hom).obj K.toGrp).X.hom :=
    MorphismProperty.pullback_snd (P := @Smooth) K.X.hom _ ‹Smooth K.X.hom›
  obtain ⟨f,_⟩ := b.compare a (𝟙 F)
  exact Q.point_hom f

private def onClasses (x : (picardIsoClasses X J).obj (op T)) : T ⟶ Q.group.X :=
  Q.onBundle j (rep_exists x).choose

private theorem onClasses_eq (F : Bun X J.toGrp T) :
    Q.onClasses j (classOf (F := bunStack X J.toGrp)
      ((bunStackEquivalence X J.toGrp T).functor.obj F)) = Q.onBundle j F := by
  let x := classOf (F := bunStack X J.toGrp) ((bunStackEquivalence X J.toGrp T).functor.obj F)
  obtain ⟨i⟩ := Quotient.exact (rep_exists x).choose_spec
  let e := (bunStackEquivalence X J.toGrp T).functor.preimage i.hom
  obtain ⟨a⟩ := (exists_extension j (rep_exists x).choose).choose_spec
  obtain ⟨b⟩ := (exists_extension j F).choose_spec
  have : Smooth ((baseChange (family X T).hom).obj K.toGrp).X.hom :=
    MorphismProperty.pullback_snd (P := @Smooth) K.X.hom _ ‹Smooth K.X.hom›
  obtain ⟨f,_⟩ := a.compare b e
  exact Q.point_hom f

private def push : picardIsoClasses X J ⟶ (schemeYoneda _).obj Q.group.X where
  app T := ↾fun x => ULift.up (Q.onClasses j (T := T.unop) x)
  naturality {S T} f := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨F,rfl⟩ := rep_exists (T := S.unop) x
    change ULift.up (Q.onClasses j (classOf (F := bunStack X J.toGrp)
      ((bunStackEquivalence X J.toGrp T.unop).functor.obj ((Bun.restrict X J.toGrp f.unop).obj F)))) =
      ULift.up.{u+1} (f.unop ≫ Q.onClasses j (classOf (F := bunStack X J.toGrp)
        ((bunStackEquivalence X J.toGrp S.unop).functor.obj F)))
    obtain ⟨G,⟨a⟩⟩ := exists_extension j F
    rw [onClasses_eq, onClasses_eq, Q.onBundle_eq j a, Q.onBundle_eq j (restrictAlong j f.unop a),
      Q.point_restrict]

private theorem extend_arrow :
    ∃ e : P.group.X ⟶ Q.group.X, ∀ {T : Over (Spec (.of k))} {F : Bun X J.toGrp T}
      {G : Bun X K.toGrp T}, Extends j F G → P.point F ≫ e = Q.point G := by
  let := P.locallyInjective
  let := P.locallySurjective
  have hw := GrothendieckTopology.W_of_isLocallyBijective (Scheme.fppfTopology.over _) P.classify
  obtain ⟨a,ha⟩ := (hw _ ((schemeSheaf _).obj Q.group.X).property).surjective (Q.push j)
  let e := (schemeYoneda _).preimage a
  have he : P.classify ≫ (schemeYoneda _).map e = Q.push j := by
    rw [Functor.map_preimage]
    exact ha
  refine ⟨e, ?_⟩
  intro T F G i
  have h := NatTrans.congr_app he (op T)
  let x := classOf (F := bunStack X J.toGrp) ((bunStackEquivalence X J.toGrp T).functor.obj F)
  have h' : P.point F ≫ e = Q.onClasses j x := congrArg (fun b => (b x).down) h
  exact h'.trans ((Q.onClasses_eq j F).trans (Q.onBundle_eq j i))

theorem extend_hom : ∃ e : P.group.toGrp ⟶ Q.group.toGrp,
    ∀ (T : Over (Spec (.of k))) (F : Bun X J.toGrp T) (G : Bun X K.toGrp T),
      Extends j F G → P.point F ≫ e.hom.hom = Q.point G := by
  obtain ⟨e,he⟩ := P.extend_arrow Q j
  have : IsMonHom e := by
    apply Semidirect.isMonHom_of_mul_comp
    intro T x y
    apply P.local_ext x
    intro S f F hF
    apply P.local_ext (f ≫ y)
    intro V g G hG
    let L := (Bun.restrict X J.toGrp g).obj F
    have hL : P.point L = g ≫ f ≫ x := (P.point_restrict g F).trans (congrArg (g ≫ ·) hF)
    obtain ⟨L',⟨a⟩⟩ := exists_extension j L
    obtain ⟨G',⟨b⟩⟩ := exists_extension j G
    obtain ⟨D,hD⟩ := P.product V L G
    obtain ⟨E,hE⟩ := Q.product V L' G'
    obtain ⟨c,_⟩ := a.exists_product b D E
    change P.point D.Q = _ at hD
    change Q.point E.Q = _ at hE
    simpa only [hL,hG,← Category.assoc,MonObj.comp_mul] using
      (show (P.point L * P.point G) ≫ e = (P.point L ≫ e) * (P.point G ≫ e) by
        rw [← hD,he c,he a,he b,hE])
  exact ⟨Grp.homMk e,fun _ _ _ i => he i⟩

end UnframedPicardRepresentation

namespace PicardKernelRepresentation
variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {J K : CommGroupScheme X.left}
  {j : J ⟶ K} (R : PicardKernelRepresentation X j)
  (P : UnframedPicardRepresentation X J) (Q : UnframedPicardRepresentation X K)
  {S T : Over (Spec (.of k))}

private theorem point_restrict (f : S ⟶ T) (F : picardKernelFiber X j T) :
    letI := kernelAction X j
    R.point ((QuotientObject.reindex J.toGrp K.X ((Over.pullback X.hom).map f)).obj F) =
      f ≫ R.point F :=
  congrArg ULift.down (R.represents.hom.naturality_apply f.op (Quotient.mk _ F))

theorem forget_hom : ∃ g : R.group.toGrp ⟶ P.group.toGrp,
    ∀ (T : Over (Spec (.of k))) (F : picardKernelFiber X j T),
      R.point F ≫ g.hom.hom = P.point (underlying F) := by
  let _ := kernelAction X j
  obtain ⟨U,hU⟩ := R.point_surjective _ (𝟙 _)
  let g := P.point (underlying U)
  have hg (T : Over (Spec (.of k))) (F : picardKernelFiber X j T) :
      R.point F ≫ g = P.point (underlying F) := by
    let _ := TwistBaseChange.action (family X T).hom J.toGrp K.X
    have h := R.point_restrict (R.point F) U
    rw [hU, Category.comp_id] at h
    obtain ⟨i⟩ := (R.point_eq_iff _ _).mp h
    exact (P.point_restrict (R.point F) (underlying U)).symm.trans (P.point_hom i.hom.e)
  have : IsMonHom g := by
    apply Semidirect.isMonHom_of_mul_comp
    intro T x y
    let _ := TwistBaseChange.action (family X T).hom J.toGrp K.X
    obtain ⟨F,rfl⟩ := R.point_surjective T x
    obtain ⟨G,rfl⟩ := R.point_surjective T y
    obtain ⟨L,⟨D,i,_⟩,hL⟩ := R.product T F G
    change R.point L = R.point F * R.point G at hL
    rw [← hL,hg,hg,hg]
    exact (P.point_hom i).symm.trans (P.point_product D)
  exact ⟨Grp.homMk g,hg⟩

open TwistBaseChange in
private lemma pulledAction {Y : Scheme.{u}} (b : Y ⟶ X.left) {W : Over Y}
    (g : W ⟶ ((baseChange b).obj J.toGrp).X)
    (y : W ⟶ (Over.pullback b).obj K.X) :
    letI := kernelAction X j
    letI := TwistBaseChange.action b J.toGrp K.X
    letI := ModObj.regular K.X
    letI := TwistBaseChange.action b K.toGrp K.X
    g • y = (g ≫ ((baseChange b).map (CommGroupScheme.groupHom j)).hom.hom) • y := by
  let _ := kernelAction X j
  let _ := ModObj.regular K.X
  apply (TwistBaseChange.point b K.X W).injective
  refine (point_smul b J.toGrp K.X g y).trans ?_
  refine (kernelAction_apply X j _ _).trans ?_
  refine Eq.trans ?_ (point_smul b K.toGrp K.X
    (g ≫ (Over.pullback b).map (CommGroupScheme.groupHom j).hom.hom) y).symm
  exact congrArg (fun z => z * TwistBaseChange.point b K.X W y)
    (point_map b (CommGroupScheme.groupHom j).hom.hom g).symm

private def alongTrivial [Smooth K.X.hom] (R : picardKernelFiber X j T) :
    Along ((baseChange (family X T).hom).map (CommGroupScheme.groupHom j))
      (underlying R) ((trivial K.toGrp).pullback (family X T).hom) := by
  let _ := kernelAction X j
  let _ := TwistBaseChange.action (family X T).hom J.toGrp K.X
  refine ⟨R.a.hom, ?_⟩
  intro W g r
  exact (R.a.equivariant g r).trans (pulledAction (j := j) (family X T).hom g (r ≫ R.a.hom))

private theorem image_trivial [Smooth K.X.hom] (F : picardKernelFiber X j T)
    (e : P.group.toGrp ⟶ Q.group.toGrp)
    (he : ∀ (T : Over (Spec (.of k))) (F : Bun X J.toGrp T) (G : Bun X K.toGrp T),
      UnframedPicardRepresentation.Extends j F G → P.point F ≫ e.hom.hom = Q.point G) :
    P.point (underlying F) ≫ e.hom.hom = 1 := by
  let b := (family X T).hom
  let H := (baseChange b).obj K.toGrp
  have : Smooth H.X.hom := MorphismProperty.pullback_snd (P := @Smooth) K.X.hom b ‹Smooth K.X.hom›
  let G := (FppfTorsor.trivial K.toGrp).pullback b
  let s : Over.mk (𝟙 (family X T).left) ⟶ G.X := (1 : Over.mk (𝟙 _) ⟶ H.X)
  rw [he T _ G (alongTrivial F), ← Q.point_hom (G.ofSection s)]
  exact Q.point_trivial

end PicardKernelRepresentation

open CategoryTheory.Limits (pullback)
open CategoryTheory.CartesianMonoidalCategory (toUnit toUnit_unique)

/-- Extension of torsors and the map from reductions to its group kernel. -/
theorem picardKernelMaps : PicardKernelMapsStatement.{u} := by
  intro k _ X J K _ _ _ j P Q
  obtain ⟨e,he⟩ := P.extend_hom Q j
  refine ⟨e,he,?_⟩
  intro R
  obtain ⟨g,hg⟩ := R.forget_hom P
  let a : R.group.toGrp ⟶ Grp.trivial (Over (Spec (.of k))) := 0
  have hw : g ≫ e = a ≫ kernelUnit Q.group.toGrp := by
    apply Grp.hom_ext
    change g.hom.hom ≫ e.hom.hom = a.hom.hom ≫ η[Q.group.X]
    rw [show a.hom.hom = toUnit R.group.X from toUnit_unique _ _]
    obtain ⟨F,hF⟩ := R.point_surjective _ (𝟙 _)
    have h := hg _ F
    rw [hF,Category.id_comp] at h
    rw [h]
    exact PicardKernelRepresentation.image_trivial P Q F e he
  let r : R.group.toGrp ⟶ kernel e := pullback.lift g a hw
  have hr : r ≫ kernelι e = g := pullback.lift_fst _ _ _
  refine ⟨r,?_⟩
  intro T F
  change R.point F ≫ (r ≫ kernelι e).hom.hom = _
  rw [hr,hg]

end Langlands.Ngo.Hitchin
