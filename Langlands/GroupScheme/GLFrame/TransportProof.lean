import Langlands.GroupScheme.GLFrame.Transport
import Langlands.GroupScheme.TorsorPullbackComparison
import Langlands.GroupScheme.Dynamic.GeneralLinearBaseChange

/-! # Scalar extension of a realized frame functor -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MatrixGroups CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.GLFrame

set_option backward.isDefEq.respectTransparency false

variable {R S T U : CommRingCat.{u}} {r : ℕ}

private lemma rebase_map {P Q : Projective R r} (e : P ⟶ Q) (f : R ⟶ S) (j : S ⟶ T)
    (x : Frame P (f ≫ j)) :
    rebase Q f j (mapFrame e x) = mapFrame ((extend f r).map e) (rebase P f j x) := by
  apply LinearEquiv.ext
  intro v
  exact ConcreteCategory.congr_hom
    ((ModuleCat.extendScalarsComp f.hom j.hom).hom.naturality (iso e).hom) (x v)

/-- The two iterated extensions to a further test agree on frames. -/
private lemma rebase_restrict (P : Projective R r) (f : R ⟶ S) (j : S ⟶ T)
    (g : T ⟶ U) (x : Frame P (f ≫ j)) :
    rebase P f (j ≫ g) (restrict (P := P) (f := f ≫ j) g x) =
      restrict (P := (extend f r).obj P) (f := j) g (rebase P f j x) := by
  let E := ModuleCat.extendScalars g.hom
  let a := (ModuleCat.extendScalarsComp (f ≫ j).hom g.hom).app P.M
  let b := (ModuleCat.extendScalarsComp f.hom (j ≫ g).hom).app P.M
  let c := (ModuleCat.extendScalarsComp j.hom g.hom).app ((extend f r).obj P).M
  let d := (ModuleCat.extendScalarsComp f.hom j.hom).app P.M
  have h : a.hom ≫ E.map d.hom = b.hom ≫ c.hom := by
    have hh : a.hom ≫ E.map d.hom = b.hom ≫ c.hom ≫ 𝟙 _ :=
      NatTrans.congr_app (ModuleCat.extendScalars_assoc f.hom j.hom g.hom) P.M
    rwa [Category.comp_id] at hh
  have h' : a.inv ≫ b.hom = E.map d.hom ≫ c.inv := by
    apply (cancel_epi a.hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply LinearEquiv.ext
  intro v
  change (E.map x.toModuleIso.hom ≫ a.inv ≫ b.hom) (standardFrame g r v) =
    (E.map (x.toModuleIso.hom ≫ d.hom) ≫ c.inv) (standardFrame g r v)
  rw [h', E.map_comp, Category.assoc]
  rfl

/-- Morphisms over the base are detected on all affine tests. -/
private lemma affine_ext {X Y : Over (Spec R)} {a b : X ⟶ Y}
    (h : ∀ (S : CommRingCat.{u}) (f : R ⟶ S) (p : Over.mk (Spec.map f) ⟶ X),
      p ≫ a = p ≫ b) : a = b := by
  apply Over.OverMorphism.ext
  refine Scheme.Cover.hom_ext X.left.affineOpenCover.openCover _ _ fun i => ?_
  let t := X.left.affineOpenCover.f i
  exact congrArg CommaMorphism.left
    (h _ (Spec.preimage (t ≫ X.hom)) (Over.homMk t (Spec.map_preimage _).symm))

private lemma affine_presentation (X : Torsor R r) :
    ∃ (S : CommRingCat.{u}) (f : R ⟶ S), Nonempty (Over.mk (Spec.map f) ≅ X.X) := by
  have : IsAffineHom X.X.hom := X.affine
  have : IsAffine X.X.left := isAffine_of_isAffineHom X.X.hom
  refine ⟨Γ(X.X.left, ⊤), Spec.preimage (X.X.left.isoSpec.inv ≫ X.X.hom),
    ⟨Over.isoMk X.X.left.isoSpec.symm (Spec.map_preimage _).symm⟩⟩

/-- Yoneda on affine tests, evaluated at an affine presentation of the source. -/
private lemma realize_map {X Y : Torsor R r}
    (α : ∀ {S : CommRingCat.{u}} (f : R ⟶ S), Point X f → Point Y f)
    (hn : ∀ {S T : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ T) (x : Point X f),
      α (f ≫ g) (restrictPoint g x) = restrictPoint g (α f x)) :
    ∃ a : X.X ⟶ Y.X, ∀ {S : CommRingCat.{u}} (f : R ⟶ S) (x : Point X f),
      x ≫ a = α f x := by
  obtain ⟨A, i, ⟨e⟩⟩ := affine_presentation X
  refine ⟨e.inv ≫ α i e.hom, ?_⟩
  intro S f x
  obtain ⟨g, hg⟩ : ∃ g : A ⟶ S, Spec.map g = (x ≫ e.inv).left :=
    ⟨_, Spec.map_preimage _⟩
  have eq : i ≫ g = f := by
    apply Spec.map_injective
    rw [Spec.map_comp, hg]
    exact Over.w (x ≫ e.inv)
  subst f
  have hx : restrictPoint g e.hom = x := by
    apply (cancel_mono e.inv).mp
    unfold restrictPoint
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact Over.OverMorphism.ext hg
  rw [← hx, hn]
  unfold restrictPoint
  rw [Category.assoc, Iso.hom_inv_id_assoc]

private lemma realize_iso {X Y : Torsor R r}
    (α : ∀ {S : CommRingCat.{u}} (f : R ⟶ S), Point X f ≃ Point Y f)
    (hn : ∀ {S T : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ T) (x : Point X f),
      α (f ≫ g) (restrictPoint g x) = restrictPoint g (α f x))
    (ha : ∀ {S : CommRingCat.{u}} (f : R ⟶ S) (a : Over.mk (Spec.map f) ⟶ (group R r).X)
      (x : Point X f), α f (a • x) = a • α f x) :
    ∃ e : X ⟶ Y, ∀ {S : CommRingCat.{u}} (f : R ⟶ S) (x : Point X f),
      x ≫ (schemeIso e).hom = α f x := by
  obtain ⟨a, h⟩ := realize_map (X := X) (Y := Y) (fun f => α f) hn
  obtain ⟨b, k⟩ := realize_map (X := Y) (Y := X) (fun f => (α f).symm) (by
    intro S T f g x
    apply (α (f ≫ g)).injective
    rw [hn, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  have hab : a ≫ b = 𝟙 _ := by
    apply affine_ext
    intro S f p
    rw [← Category.assoc, h, k, Equiv.symm_apply_apply, Category.comp_id]
  have hba : b ≫ a = 𝟙 _ := by
    apply affine_ext
    intro S f p
    rw [← Category.assoc, k, h, Equiv.apply_symm_apply, Category.comp_id]
  refine ⟨(⟨⟨a, b, hab, hba⟩, ?_⟩ : FppfTorsor.Hom X Y), h⟩
  intro Z m x
  change (m • x) ≫ a = m • (x ≫ a)
  apply affine_ext
  intro S f p
  rw [← Category.assoc, ModObj.comp_smul, ModObj.comp_smul, ← Category.assoc, h, h, ha]

/-- The composite test and the test viewed over the old base differ by `Spec.map_comp`. -/
private def testMap (f : R ⟶ S) (j : S ⟶ T) :
    Over.mk (Spec.map (f ≫ j)) ⟶ (Over.map (Spec.map f)).obj (Over.mk (Spec.map j)) :=
  Over.homMk (𝟙 (Spec T)) ((Category.id_comp _).trans (Spec.map_comp f j).symm)

/-- Project a point to the original torsor over the composite test. -/
private def project (X : Torsor R r) (f : R ⟶ S) (j : S ⟶ T) :
    Point ((pull f r).obj X) j ≃ Point X (f ≫ j) where
  toFun x := testMap f j ≫ X.pullbackPointsEquiv (Spec.map f) _ x
  invFun := rebasePoint f j
  left_inv x := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext (f := X.X.hom) (g := Spec.map f)
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ = x.left ≫ pullback.fst _ _
      rw [pullback.lift_fst]
      exact Category.id_comp _
    · change pullback.lift _ _ _ ≫ pullback.snd _ _ = x.left ≫ pullback.snd _ _
      rw [pullback.lift_snd]
      exact (Over.w x).symm
  right_inv x := by
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ pullback.lift x.left _ _ ≫ pullback.fst _ _ = x.left
    rw [Category.id_comp, pullback.lift_fst]

private lemma project_left (X : Torsor R r) (f : R ⟶ S) (j : S ⟶ T)
    (x : Point ((pull f r).obj X) j) :
    (project X f j x).left = x.left ≫ pullback.fst X.X.hom (Spec.map f) :=
  Category.id_comp _

private lemma project_restrict (X : Torsor R r) (f : R ⟶ S) (j : S ⟶ T) (g : T ⟶ U)
    (x : Point ((pull f r).obj X) j) :
    project X f (j ≫ g) (restrictPoint g x) = restrictPoint g (project X f j x) := by
  apply Over.OverMorphism.ext
  rw [project_left]
  change (Spec.map g ≫ x.left) ≫ _ = Spec.map g ≫ (project X f j x).left
  rw [Category.assoc, project_left]

private lemma project_map {X Y : Torsor R r} (e : X ⟶ Y) (f : R ⟶ S) (j : S ⟶ T)
    (x : Point ((pull f r).obj X) j) :
    project Y f j (x ≫ (schemeIso ((pull f r).map e)).hom) =
      project X f j x ≫ (schemeIso e).hom := by
  change testMap f j ≫ Y.pullbackPointsEquiv (Spec.map f) _
    (x ≫ (FppfTorsor.Hom.pullback e (Spec.map f)).iso.hom) = _
  rw [FppfTorsor.pullbackPointsEquiv_map, ← Category.assoc]
  rfl

private lemma matrix_entry (f : R ⟶ T) (a : Over.mk (Spec.map f) ⟶ (group R r).X)
    (k l : Fin r) :
    (Scheme.ΓSpecIso T).inv (matrix r f a k l) =
      GeneralLinear.pointsEquiv (Fin r) R (Over.mk (Spec.map f)) a k l := by
  let := f.hom.toAlgebra
  exact congrArg (fun m : GL (Fin r) Γ(Spec T, ⊤) => m k l)
    (GeneralLinear.pointsEquiv_eq_affinePointsEquiv (n := Fin r) (R := R)
      (CommAlgCat.of R T) a).symm

/-- Read the old group point by projecting through the inverse change of group. -/
private def projectGroup (f : R ⟶ S) (j : S ⟶ T)
    (a : Over.mk (Spec.map j) ⟶ (group S r).X) :
    Over.mk (Spec.map (f ≫ j)) ⟶ (group R r).X :=
  testMap f j ≫ baseChangePointsEquiv (Spec.map f) (group R r) _
    (a ≫ (groupIso f r).inv.hom.hom)

private lemma projectGroup_matrix (f : R ⟶ S) (j : S ⟶ T)
    (a : Over.mk (Spec.map j) ⟶ (group S r).X) :
    matrix r (f ≫ j) (projectGroup f j a) = matrix r j a := by
  apply Matrix.GeneralLinearGroup.ext
  intro k l
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso T).inv).1
  rw [matrix_entry, matrix_entry, projectGroup, GeneralLinear.pointsEquiv_comp_apply,
    ← GeneralLinear.pointsEquiv_comp_baseChangeIso_hom]
  change (𝟙 (Spec T) : Spec T ⟶ Spec T).appTop
    (GeneralLinear.pointsEquiv (Fin r) S _
      ((a ≫ (groupIso f r).inv.hom.hom) ≫ (groupIso f r).hom.hom.hom) k l) = _
  rw [Scheme.Hom.id_appTop, Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id,
    Grp.id_hom_hom, Category.comp_id]
  rfl

private lemma project_smul (X : Torsor R r) (f : R ⟶ S) (j : S ⟶ T)
    (a : Over.mk (Spec.map j) ⟶ (group S r).X) (x : Point ((pull f r).obj X) j) :
    project X f j (a • x) = projectGroup f j a • project X f j x := by
  let y : Over.mk (Spec.map j) ⟶ ((X.pullback (Spec.map f)).changeGroup (groupIso f r)).X := x
  change testMap f j ≫ X.pullbackPointsEquiv (Spec.map f) _ (a • y) = _
  rw [FppfTorsor.changeGroup_smul, FppfTorsor.pullbackPointsEquiv_smul, ModObj.comp_smul]
  rfl

variable (F : Realization.{u} r)

/-- Project a pullback point, rebase its frame, and read this as a point over the new base. -/
private def onPoints (P : Projective R r) (f : R ⟶ S) (j : S ⟶ T) :
    Point ((pull f r).obj ((F.functor R).obj P)) j ≃
      Point ((F.functor S).obj ((extend f r).obj P)) j :=
  (project _ f j).trans ((F.point P (f ≫ j)).trans
    ((rebase P f j).trans (F.point ((extend f r).obj P) j).symm))

private lemma point_onPoints (P : Projective R r) (f : R ⟶ S) (j : S ⟶ T)
    (x : Point ((pull f r).obj ((F.functor R).obj P)) j) :
    F.point ((extend f r).obj P) j (onPoints F P f j x) =
      rebase P f j (F.point P (f ≫ j) (project _ f j x)) :=
  Equiv.apply_symm_apply _ _

private lemma onPoints_natural (P : Projective R r) (f : R ⟶ S) (j : S ⟶ T) (g : T ⟶ U)
    (x : Point ((pull f r).obj ((F.functor R).obj P)) j) :
    onPoints F P f (j ≫ g) (restrictPoint g x) = restrictPoint g (onPoints F P f j x) := by
  apply (F.point ((extend f r).obj P) (j ≫ g)).injective
  rw [point_onPoints, project_restrict, F.natural, point_onPoints]
  change rebase P f (j ≫ g) (F.point P ((f ≫ j) ≫ g) (restrictPoint g (project _ f j x))) = _
  rw [F.natural, rebase_restrict]

private lemma onPoints_smul (P : Projective R r) (f : R ⟶ S) (j : S ⟶ T)
    (a : Over.mk (Spec.map j) ⟶ (group S r).X)
    (x : Point ((pull f r).obj ((F.functor R).obj P)) j) :
    onPoints F P f j (a • x) = a • onPoints F P f j x := by
  apply (F.point ((extend f r).obj P) j).injective
  rw [point_onPoints, project_smul, F.equivariant, F.equivariant, point_onPoints,
    projectGroup_matrix]
  rfl

private lemma exists_component (P : Projective R r) (f : R ⟶ S) :
    ∃ e : (pull f r).obj ((F.functor R).obj P) ⟶ (F.functor S).obj ((extend f r).obj P),
      ∀ {T : CommRingCat.{u}} (j : S ⟶ T) (x : Point ((pull f r).obj ((F.functor R).obj P)) j),
        x ≫ (schemeIso e).hom = onPoints F P f j x :=
  realize_iso (fun j => onPoints F P f j) (fun j g => onPoints_natural F P f j g)
    (fun j => onPoints_smul F P f j)

private def component (f : R ⟶ S) (P : Projective R r) :
    (pull f r).obj ((F.functor R).obj P) ⟶ (F.functor S).obj ((extend f r).obj P) :=
  (exists_component F P f).choose

private lemma point_component (P : Projective R r) (f : R ⟶ S) (j : S ⟶ T)
    (x : Point ((pull f r).obj ((F.functor R).obj P)) j) :
    F.point ((extend f r).obj P) j (x ≫ (schemeIso (component F f P)).hom) =
      rebase P f j (F.point P (f ≫ j) (project _ f j x)) := by
  rw [component, (exists_component F P f).choose_spec, point_onPoints]

private lemma component_natural (f : R ⟶ S) {P Q : Projective R r} (e : P ⟶ Q) :
    (pull f r).map ((F.functor R).map e) ≫ component F f Q =
      component F f P ≫ (F.functor S).map ((extend f r).map e) := by
  apply FppfTorsor.Hom.ext
  apply Iso.ext
  apply affine_ext
  intro T j x
  apply (F.point ((extend f r).obj Q) j).injective
  change F.point _ j (x ≫ (schemeIso ((pull f r).map ((F.functor R).map e))).hom ≫
      (schemeIso (component F f Q)).hom) =
    F.point _ j (x ≫ (schemeIso (component F f P)).hom ≫
      (schemeIso ((F.functor S).map ((extend f r).map e))).hom)
  rw [← Category.assoc, ← Category.assoc, point_component, project_map, F.map_point,
    F.map_point, point_component, rebase_map]

private def comparison (f : R ⟶ S) :
    F.functor R ⋙ pull f r ≅ extend f r ⋙ F.functor S :=
  NatIso.ofComponents (fun P => asIso (component F f P)) (fun e => component_natural F f e)

private lemma project_lift (X : Torsor R r) (f : R ⟶ S) (i : R ⟶ T) (j : S ⟶ U)
    (g : T ⟶ U) (h : i ≫ g = f ≫ j) (x : Point X i) :
    project X f j (liftPoint f j g h x) = (h ▸ restrictPoint g x : Point X (f ≫ j)) := by
  have hc (k : R ⟶ U) (w : i ≫ g = k) :
      (w ▸ restrictPoint g x : Point X k).left = Spec.map g ≫ x.left := by
    subst k
    rfl
  apply Over.OverMorphism.ext
  rw [project_left, hc]
  exact pullback.lift_fst _ _ _

private lemma point_cast (P : Projective R r) (i k : R ⟶ T) (h : i = k)
    (x : Point ((F.functor R).obj P) i) :
    F.point P k (h ▸ x) = (h ▸ F.point P i x : Frame P k) := by
  subst k
  rfl

/-- Every realization of frames commutes with scalar extension, including the
transport of a section along an arbitrary commutative square of affine tests. -/
theorem transport : TransportStatement.{u} := by
  intro r F
  refine ⟨⟨fun f => comparison F f, ?_, ?_⟩⟩
  · intro R S U P f j x
    change F.point _ j (rebasePoint f j x ≫ (schemeIso (component F f P)).hom) = _
    rw [point_component, show project _ f j (rebasePoint f j x) = x from
      (project _ f j).apply_symm_apply x]
  · intro R S T U P f i j g h x
    change F.point _ j (liftPoint f j g h x ≫ (schemeIso (component F f P)).hom) = _
    rw [point_component, project_lift, point_cast, F.natural]
    rfl

end Langlands.GroupScheme.GLFrame
