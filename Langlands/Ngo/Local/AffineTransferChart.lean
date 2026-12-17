import Langlands.Ngo.Local.AffineRootChart

/-! # Specialization of the transfer comparison to an affine parameter -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
universe u v w z t

namespace Langlands.Ngo.Cameral.AffineChart
open FixedChart

private theorem comp_point {X Y Z : Scheme.{u}} (b : Y ⟶ X) (c : Z ⟶ Y) (M : GroupScheme X)
    (T : Over Z) (x : T ⟶ ((baseChange (c ≫ b)).obj M).X) :
    baseChangePointsEquiv b M ((Over.map c).obj T)
      (baseChangePointsEquiv c ((baseChange b).obj M) T (x ≫ (baseChangeCompIso b c M).hom.hom.hom)) =
    (Over.mapComp c b).inv.app T ≫ baseChangePointsEquiv (c ≫ b) M T x := by
  rw [baseChangePointsEquiv_base_comp, Category.assoc, ← Grp.comp_hom_hom,
    Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]

variable {k : Type u} [Field k] {I : Type v} [Finite I] {J : Type w} [Finite J]
  {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
  {G : RootDatum I X Y} {H : RootDatum J X Y} {h : IsRootSubdatum G H}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E C : Type t} [Group D] [Group E] [Group C]
  {ρ : EtaleRightTorsor S D} {σ : EtaleRightTorsor S E} {Q : EtaleRightTorsor S C}
  {a : D →* G.Aut} {b : E →* H.Aut} {θ : C →* D} {φ : C →* E}
  {A : ToralTwist f ρ a} {B : ToralTwist f σ b}
  {δ : Q.ChangeOfGroup ρ θ} {η : Q.ChangeOfGroup σ φ}
  {ν : B.base.bundle ⟶ A.base.bundle} {l : IsFramedTransfer h A B δ η ν}
  {M : GroupScheme A.base.bundle.left} {N : GroupScheme B.base.bundle.left}
  {e : Evaluation A M} {e' : Evaluation B N}
  {R : Type u} [CommRing R] {r : Spec (CommRingCat.of R) ⟶ S}
  (s : Q.F.obj (op (Over.mk r))) (c : Over.mk r ⟶ B.base.bundle)
  (L : CommAlgCat.{u} (CommRingCat.of R))
  (w : HasTransfer l e e') (he : e.IsRoot) (he' : e'.IsRoot)

private theorem section_id : Q.F.map (𝟙 (source r L)).op (sectionAt s L) = sectionAt s L := by
  rw [op_id, Q.F.map_id]; rfl

private theorem assoc_param : 𝟙 (source r L) ≫ proj r L ≫ c ≫ ν = (proj r L ≫ c) ≫ ν := by
  rw [Category.id_comp, Category.assoc]

private abbrev assocTest (δ : Q.ChangeOfGroup ρ θ) (ν : B.base.bundle ⟶ A.base.bundle) :
    testAt δ s (c ≫ ν) L ⟶ test (δ.map.app _ (sectionAt s L)) ((proj r L ≫ c) ≫ ν) :=
  testMap (𝟙 (source r L)) ((NatTrans.naturality_apply δ.map (𝟙 (source r L)).op
    (sectionAt s L)).symm.trans (congrArg (δ.map.app _) (section_id s L))) (assoc_param (ν := ν) c L)

private theorem assocTest_id (δ : Q.ChangeOfGroup ρ θ) (ν : B.base.bundle ⟶ A.base.bundle) :
    (assocTest s c L δ ν).hom.toRingHom = RingHom.id Γ((source r L).left, ⊤) := by
  unfold assocTest
  rw [testMap_hom, Over.id_left, Scheme.Hom.id_appTop]
  rfl

private abbrev ambientAt (l : IsFramedTransfer h A B δ η ν) :
    testAt δ s (c ≫ ν) L ⟶ (transferTest k h).obj (testAt η s c L) :=
  assocTest s c L δ ν ≫ ambientTest l (sectionAt s L) (proj r L ≫ c)

private abbrev intermediate (ν : B.base.bundle ⟶ A.base.bundle) (M : GroupScheme A.base.bundle.left)
    (x : ((baseChange (c ≫ ν).left).obj M).affinePoints L) :
    Over.mk (proj r L ≫ c).left ⟶ ((baseChange ν.left).obj M).X :=
  baseChangePointsEquiv c.left ((baseChange ν.left).obj M) ((algSpec _).obj (op L))
    (x ≫ (baseChangeCompIso ν.left c.left M).hom.hom.hom)

local instance source_affine : IsAffine (source r L).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of L)))

include he in
private theorem source_point (δ : Q.ChangeOfGroup ρ θ) (ν : B.base.bundle ⟶ A.base.bundle)
    (x : ((baseChange (c ≫ ν).left).obj M).affinePoints L) :
    he.chart δ (sectionAt s L) ((proj r L ≫ c) ≫ ν)
        (baseChangePointsEquiv ν.left M (Over.mk (proj r L ≫ c).left) (intermediate c L ν M x)) =
      rootMap (assocTest s c L δ ν) (inChart δ s (c ≫ ν) he L x) := by
  let T := (algSpec _).obj (op L)
  let y := intermediate c L ν M x
  have hz : baseChangePointsEquiv ν.left M (Over.mk (proj r L ≫ c).left) y =
      overParameter (𝟙 (source r L)) (assoc_param (ν := ν) c L) ≫
        baseChangePointsEquiv (c ≫ ν).left M T x := by
    exact comp_point ν.left c.left M T x
  exact (congrArg (he.chart δ (sectionAt s L) ((proj r L ≫ c) ≫ ν)) hz).trans
    (he.chart_naturality δ (𝟙 (source r L)) (section_id s L) (assoc_param (ν := ν) c L)
      (baseChangePointsEquiv (c ≫ ν).left M T x))

private theorem rootMap_comp {I : Type v} {G : RootDatum I X Y} {P P' P'' : Test k G}
    (u : P ⟶ P') (v : P' ⟶ P'') (z : rootPoints k G P) :
    rootMap v (rootMap u z) = rootMap (u ≫ v) z := by
  apply Subtype.ext
  exact ConcreteCategory.congr_hom ((fixed k G).map_comp u v).symm z.val

include w he he' in
theorem inChart_transfer (x : ((baseChange (c ≫ ν).left).obj M).affinePoints L) :
    inChart η s c he' L (x ≫ (w.atParameter c.left).hom.hom) =
      transferRootPoints h (testAt η s c L) (rootMap (ambientAt s c L l)
        (inChart δ s (c ≫ ν) he L x)) := by
  let T := (algSpec _).obj (op L)
  let y := baseChangePointsEquiv c.left ((baseChange ν.left).obj M) T
    (x ≫ (baseChangeCompIso ν.left c.left M).hom.hom.hom)
  have hy : baseChangePointsEquiv c.left N T (x ≫ (w.atParameter c.left).hom.hom) =
      y ≫ w.hom.hom.hom := by
    rw [HasTransfer.atParameter, Grp.comp_hom_hom, ← Category.assoc]
    exact baseChangePointsEquiv_comp c.left w.hom T _
  refine (congrArg (he'.chart η (sectionAt s L) (proj r L ≫ c)) hy).trans ?_
  refine (MatchesTransfer.chart (sectionAt s L) (proj r L ≫ c) w.matchesTransfer he he' y).trans ?_
  apply congrArg (transferRootPoints h (testAt η s c L))
  exact (congrArg (rootMap (ambientTest l (sectionAt s L) (proj r L ≫ c)))
    (source_point s c L he δ ν x)).trans (rootMap_comp _ _ _)

variable (a₀ : toralInvariants k H →+* R)
    (ha : param (η.map.app _ s) c = Spec.map (CommRingCat.ofHom a₀))

/-- Structure map of the ambient parameter in the same frame. -/
abbrev ambientParam (h : IsRootSubdatum G H) (a₀ : toralInvariants k H →+* R) :
    toralInvariants k G →+* R := a₀.comp (Subalgebra.inclusion (invariants_le k h)).toRingHom

include ha in
theorem ambient_spec (l : IsFramedTransfer h A B δ η ν) :
    param (δ.map.app _ s) (c ≫ ν) = Spec.map (CommRingCat.ofHom (ambientParam h a₀)) := by
  rw [param_transfer l, ha]
  exact (Spec.map_comp (CommRingCat.ofHom (Subalgebra.inclusion (invariants_le k h)).toRingHom)
    (CommRingCat.ofHom a₀)).symm

include ha in
private theorem testIso_transfer (l : IsFramedTransfer h A B δ η ν) :
    ambientAt s c L l ≫ (transferTest k h).map (testIso η s c a₀ L ha).hom =
      (testIso δ s (c ≫ ν) (ambientParam h a₀) L (ambient_spec s c a₀ ha l)).hom := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  change (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom
    ((assocTest s c L δ ν).hom.toRingHom x) = (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom x
  rw [assocTest_id]
  rfl

private theorem transfer_square {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) (G : D ⥤ GrpCat.{u}) (H : C ⥤ GrpCat.{u}) (α : F ⋙ G ⟶ H)
    {P : D} {L L' : C} (u : P ⟶ F.obj L) (v : L ⟶ L') (j : P ⟶ F.obj L')
    (hj : u ≫ F.map v = j) (z : G.obj P) :
    H.map v (α.app L (G.map u z)) = α.app L' (G.map j z) := by
  subst j
  rw [G.map_comp]
  exact ConcreteCategory.congr_hom (α.naturality v).symm (G.map u z)

include w he he' ha in
/-- On the points of every algebra over the parameter, specialization of the
transfer is the split restriction map under the two chart isomorphisms. -/
theorem pointIso_transfer (x : ((baseChange (c ≫ ν).left).obj M).affinePoints L) :
    (pointIso η s c a₀ ha he').hom.app L (x ≫ (w.atParameter c.left).hom.hom) =
      transferRootPoints h ((parameterTest a₀).obj L)
        ((pointIso δ s (c ≫ ν) (ambientParam h a₀) (ambient_spec s c a₀ ha l) he).hom.app L x) := by
  refine (congrArg (rootMap (testIso η s c a₀ L ha).hom)
    (inChart_transfer s c L w he he' x)).trans ?_
  exact transfer_square (transferTest k h) (rootFunctor k G) (rootFunctor k H) (transferRoot k h)
    (ambientAt s c L l) (testIso η s c a₀ L ha).hom _
    (testIso_transfer s c L a₀ ha l) (inChart δ s (c ≫ ν) he L x)

end Langlands.Ngo.Cameral.AffineChart
