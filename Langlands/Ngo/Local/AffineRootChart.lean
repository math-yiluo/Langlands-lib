import Langlands.Ngo.Local.TransferChart
import Langlands.Ngo.CameralScalarCover

/-! # Affine points of a root realization in a torsor section -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
universe u v w z

namespace Langlands.Ngo.Cameral.AffineChart
open FixedChart
open scoped CategoryTheory.MonObj

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E : Type v} [Group D] {ρ : EtaleRightTorsor S D} [Group E] {Q : EtaleRightTorsor S E}
  {a : D →* P.Aut} {θ : E →* D} {A : ToralTwist f ρ a}
  {R : Type u} [CommRing R] {r : Spec (CommRingCat.of R) ⟶ S}
  (δ : Q.ChangeOfGroup ρ θ) (s : Q.F.obj (op (Over.mk r))) (c : Over.mk r ⟶ A.base.bundle)
  {M : GroupScheme A.base.bundle.left} {e : Evaluation A M}
  (a₀ : toralInvariants k P →+* R)
  (ha : param (δ.map.app _ s) c = Spec.map (CommRingCat.ofHom a₀))
  (L : CommAlgCat.{u} (CommRingCat.of R))

abbrev source (r : Spec (CommRingCat.of R) ⟶ S) (L : CommAlgCat.{u} (CommRingCat.of R)) :=
  (Over.map r).obj ((algSpec _).obj (op L))

def proj (r : Spec (CommRingCat.of R) ⟶ S) (L : CommAlgCat.{u} (CommRingCat.of R)) :
    source r L ⟶ Over.mk r := Over.homMk ((algSpec _).obj (op L)).hom rfl

abbrev sectionAt := Q.F.map (proj r L).op s

abbrev testAt := test (δ.map.app _ (sectionAt s L)) (proj r L ≫ c)

private theorem paramAt (ha : param (δ.map.app _ s) c = Spec.map (CommRingCat.ofHom a₀)) :
    param (δ.map.app _ (sectionAt s L)) (proj r L ≫ c) =
      Spec.map (CommRingCat.ofHom ((algebraMap R L).comp a₀)) := by
  unfold sectionAt
  rw [NatTrans.naturality_apply, param_pre, ha]
  exact (Spec.map_comp (CommRingCat.ofHom a₀) (CommRingCat.ofHom (algebraMap R L))).symm

private theorem spec_coord {B C : Type u} [CommRing B] [CommRing C] (g : B →+* C) :
    (Scheme.ΓSpecIso (CommRingCat.of C)).hom.hom.comp
      (coord (Spec.map (CommRingCat.ofHom g))) = g := by
  change (((Scheme.ΓSpecIso _).inv ≫ (Spec.map (CommRingCat.ofHom g)).appTop) ≫
    (Scheme.ΓSpecIso _).hom).hom = _
  rw [← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

private def algIso {B : Type u} [CommRing B] {Y Z : CommAlgCat.{u} B}
    (i : Y ≃+* Z) (h : ∀ b, i (algebraMap B Y b) = algebraMap B Z b) : Y ≅ Z :=
  CommAlgCat.isoMk ({ i with commutes' := h } : Y ≃ₐ[B] Z)

/-- Global functions on an affine test in the chosen frame. -/
def testIso (ha : param (δ.map.app _ s) c = Spec.map (CommRingCat.ofHom a₀)) :
    testAt δ s c L ≅ (parameterTest a₀).obj L :=
  algIso (Scheme.ΓSpecIso (CommRingCat.of L)).commRingCatIsoToRingEquiv (by
    intro b
    change (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom
      (coord (param (δ.map.app _ (sectionAt s L)) (proj r L ≫ c)) b) = _
    rw [paramAt δ s c a₀ L ha]
    exact DFunLike.congr_fun (spec_coord ((algebraMap R L).comp a₀)) b)

variable {L} {L' : CommAlgCat.{u} (CommRingCat.of R)}

def testChange (r : Spec (CommRingCat.of R) ⟶ S) (g : L ⟶ L') : source r L' ⟶ source r L :=
  (Over.map r).map ((algSpec _).map g.op)

theorem proj_comp (r : Spec (CommRingCat.of R) ⟶ S) (g : L ⟶ L') :
    testChange r g ≫ proj r L = proj r L' := Over.OverMorphism.ext (Over.w _)

theorem section_change (g : L ⟶ L') :
    Q.F.map (testChange r g).op (sectionAt s L) = sectionAt s L' := by
  unfold sectionAt
  rw [← ConcreteCategory.comp_apply, ← Q.F.map_comp, ← op_comp, proj_comp]

theorem param_change (g : L ⟶ L') : testChange r g ≫ proj r L ≫ c = proj r L' ≫ c := by
  rw [← Category.assoc, proj_comp]

abbrev chartMap (g : L ⟶ L') : testAt δ s c L ⟶ testAt δ s c L' :=
  testMap (testChange r g) ((NatTrans.naturality_apply δ.map (testChange r g).op
    (sectionAt s L)).symm.trans (congrArg (δ.map.app _) (section_change s g))) (param_change c g)

include ha in
theorem testIso_natural (g : L ⟶ L') :
    chartMap δ s c g ≫ (testIso δ s c a₀ L' ha).hom =
      (testIso δ s c a₀ L ha).hom ≫ (parameterTest a₀).map g := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  change (Scheme.ΓSpecIso (CommRingCat.of L')).hom.hom
      ((chartMap δ s c g).hom.toRingHom x) = _
  unfold chartMap
  rw [testMap_hom]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom g.hom.toRingHom)) x

variable (he : e.IsRoot)

/-- The comparison before rewriting global functions on the spectrum. -/
def inChart (he : e.IsRoot) (L : CommAlgCat.{u} (CommRingCat.of R)) :
    ((baseChange c.left).obj M).affinePoints L ≃* rootPoints k P (testAt δ s c L) :=
  have : IsAffine (source r L).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of L)))
  (baseChangePointsEquiv c.left M ((algSpec _).obj (op L))).trans
    (he.chart δ (sectionAt s L) (proj r L ≫ c))

include he in
theorem inChart_natural (g : L ⟶ L') (x : ((baseChange c.left).obj M).affinePoints L) :
    inChart δ s c he L' (((baseChange c.left).obj M).affinePointMap g x) =
      rootMap (chartMap δ s c g) (inChart δ s c he L x) := by
  have : IsAffine (source r L).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of L)))
  have : IsAffine (source r L').left := inferInstanceAs (IsAffine (Spec (CommRingCat.of L')))
  refine (congrArg (he.chart δ (sectionAt s L') (proj r L' ≫ c))
    (baseChangePointsEquiv_naturality c.left M ((algSpec _).map g.op) x)).trans ?_
  exact he.chart_naturality δ (testChange r g) (section_change s g) (param_change c g)
    (baseChangePointsEquiv c.left M ((algSpec _).obj (op L)) x)

private def assemble {C : Type*} [Category* C] {D : Type*} [Category* D]
    (F : C ⥤ GrpCat.{u}) (T : C ⥤ D) (H : D ⥤ GrpCat.{u})
    (U : C → D) (m : ∀ {L L' : C}, (L ⟶ L') → (U L ⟶ U L'))
    (i : ∀ L, U L ≅ T.obj L) (f : ∀ L, F.obj L ≃* H.obj (U L))
    (hi : ∀ {L L' : C} (g : L ⟶ L'), m g ≫ (i L').hom = (i L).hom ≫ T.map g)
    (hf : ∀ {L L' : C} (g : L ⟶ L') (x : F.obj L), f L' (F.map g x) = H.map (m g) (f L x)) :
    F ≅ T ⋙ H :=
  NatIso.ofComponents (fun L => (f L).toGrpIso ≪≫ H.mapIso (i L)) (by
    intro L L' g
    apply GrpCat.ext
    intro x
    refine (congrArg (H.map (i L').hom) (hf g x)).trans ?_
    have h := congrArg H.map (hi g)
    rw [Functor.map_comp, Functor.map_comp] at h
    exact ConcreteCategory.congr_hom h (f L x))

/-- The affine point functor of the pulled back group in a single frame. -/
def pointIso (ha : param (δ.map.app _ s) c = Spec.map (CommRingCat.ofHom a₀)) (he : e.IsRoot) :
    ((baseChange c.left).obj M).affinePointFunctor ≅ parameterTest a₀ ⋙ rootFunctor k P :=
  assemble ((baseChange c.left).obj M).affinePointFunctor (parameterTest a₀) (rootFunctor k P) (testAt δ s c)
    (chartMap δ s c) (fun L => testIso δ s c a₀ L ha) (inChart δ s c he)
    (testIso_natural δ s c a₀ ha) (inChart_natural δ s c he)

include he ha in
theorem pointIso_apply (x : ((baseChange c.left).obj M).affinePoints L) :
    (pointIso δ s c a₀ ha he).hom.app L x =
      rootMap (testIso δ s c a₀ L ha).hom (inChart δ s c he L x) := rfl

end Langlands.Ngo.Cameral.AffineChart
