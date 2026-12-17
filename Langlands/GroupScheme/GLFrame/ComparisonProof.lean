import Langlands.GroupScheme.GLFrame.Comparison
import Langlands.GroupScheme.GLFrame.RealizationProof
import Langlands.GroupScheme.GLFrame.EquivalenceProof
import Langlands.GroupScheme.GLFrame.TransportProof
import Langlands.GroupScheme.Dynamic.GeneralLinearBaseChange

/-! # Coherence of the affine frame equivalence -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct ChangeOfRings

namespace Langlands.GroupScheme.GLFrame

set_option backward.isDefEq.respectTransparency false

variable {R S T U : CommRingCat.{u}} {r : ℕ}

private theorem group_id (R : CommRingCat.{u}) (r : ℕ) (b : Spec R ⟶ Spec R) (h : b = 𝟙 _) :
    GeneralLinear.baseChangeIso (Fin r) b =
      eqToIso (congrArg (fun k => (baseChange k).obj (group R r)) h) ≪≫
        baseChangeIdIso (group R r) := by
  subst b
  simp only [eqToIso_refl, Iso.refl_trans]
  apply Iso.ext
  refine hom_ext_points fun Z x => GeneralLinear.points_ext fun i j => ?_
  rw [GeneralLinear.pointsEquiv_comp_baseChangeIso_hom,
    GeneralLinear.pointsEquiv_apply_apply, GeneralLinear.pointsEquiv_apply_apply,
    baseChangePointsEquiv_left, Over.comp_left, baseChangeIdIso_hom_left]
  rfl

private theorem group_comp (r : ℕ) (b : Spec S ⟶ Spec R) (c : Spec T ⟶ Spec S)
    (d : Spec T ⟶ Spec R) (h : c ≫ b = d) :
    (baseChange c).mapIso (GeneralLinear.baseChangeIso (Fin r) b) ≪≫
        GeneralLinear.baseChangeIso (Fin r) c =
      Descent.pullbackComparison b c d h (group R r) ≪≫ GeneralLinear.baseChangeIso (Fin r) d := by
  apply Iso.ext
  refine hom_ext_points fun Z x => GeneralLinear.points_ext fun i j => ?_
  simp only [Iso.trans_hom, Functor.mapIso_hom, Grp.comp_hom_hom, ← Category.assoc]
  rw [GeneralLinear.pointsEquiv_comp_baseChangeIso_hom, baseChangePointsEquiv_comp,
    GeneralLinear.pointsEquiv_comp_baseChangeIso_hom,
    GeneralLinear.pointsEquiv_comp_baseChangeIso_hom,
    GeneralLinear.pointsEquiv_apply_apply, GeneralLinear.pointsEquiv_apply_apply]
  simp only [baseChangePointsEquiv_left, Over.comp_left, Category.assoc,
    Descent.pullbackComparison_hom_fst]
  rfl

private theorem frame_id (P : Projective R r) (j : R ⟶ U) (x : Frame P (𝟙 R ≫ j)) :
    mapFrame (unit P) (rebase P (𝟙 R) j x) = x := by
  apply LinearEquiv.ext
  intro v
  exact congrArg (fun a => a (x v)) (congr_app (ModuleCat.extendScalars_id_comp j.hom) P.M)

private theorem frame_comp (P : Projective R r) (f : R ⟶ S) (g : S ⟶ T) (j : T ⟶ U)
    (x : Frame P (f ≫ g ≫ j)) :
    rebase ((extend f r).obj P) g j (rebase P f (g ≫ j) x) =
      mapFrame (comp P f g) (rebase P (f ≫ g) j x) := by
  apply LinearEquiv.ext
  intro v
  exact congrArg (fun a => a (x v))
    (congr_app (ModuleCat.extendScalars_assoc f.hom g.hom j.hom) P.M).symm

private theorem restrict_standard (f : R ⟶ S) (r : ℕ) :
    restrict f (standardFrame (𝟙 R) r) = standardFrame f r := by
  suffices h : (restrict f (standardFrame (𝟙 R) r)).symm.toModuleIso.hom =
      (standardFrame f r).symm.toModuleIso.hom by
    exact congrArg LinearEquiv.symm (LinearEquiv.toLinearMap_injective
      (congrArg ModuleCat.Hom.hom h))
  apply ModuleCat.ExtendScalars.hom_ext (f := f.hom) (M := (standard R r).M)
  intro m
  let := f.hom.toAlgebra
  change TensorProduct.piScalarRight R S S (Fin r)
    ((ModuleCat.extendScalars f.hom).map (standardFrame (𝟙 R) r).toModuleIso.inv
      ((ModuleCat.extendScalarsComp (RingHom.id R) f.hom).hom.app (standard R r).M
        ((1 : S) ⊗ₜ[R] m))) = TensorProduct.piScalarRight R S S (Fin r) ((1 : S) ⊗ₜ[R] m)
  rw [ModuleCat.extendScalarsComp_hom_app_one_tmul, ModuleCat.ExtendScalars.map_tmul]
  have hm : (standardFrame (𝟙 R) r).toModuleIso.inv ((1 : R) ⊗ₜ[R,RingHom.id R] m) = m := by
    change TensorProduct.piScalarRight R R R (Fin r) ((1 : R) ⊗ₜ[R] m) = m
    rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
    funext i
    exact mul_one (m i)
  rw [hm]

private theorem standard_point (F : Realization.{u} r) (f : R ⟶ S) :
    F.point (standard R r) f (F.standardPointAt f) = standardFrame f r := by
  change F.point (standard R r) (𝟙 R ≫ f) (restrictPoint f (F.standardPoint R)) = _
  rw [F.natural, Realization.standardPoint, Equiv.apply_symm_apply]
  exact restrict_standard f r

/-- Affine tests with arbitrary structure maps detect equality of scheme morphisms. -/
private theorem affine_ext (X : Torsor R r) {Y : Scheme.{u}} {a b : X.X.left ⟶ Y}
    (h : ∀ (U : CommRingCat.{u}) (j : R ⟶ U) (x : Point X j), x.left ≫ a = x.left ≫ b) :
    a = b := by
  refine Scheme.Cover.hom_ext X.X.left.affineOpenCover.openCover _ _ fun i => ?_
  let t := X.X.left.affineOpenCover.f i
  exact h _ (Spec.preimage (t ≫ X.X.hom)) (Over.homMk t (Spec.map_preimage _).symm)

private theorem rebase_fst {X : Torsor R r} (f : R ⟶ S) (j : S ⟶ U)
    (x : Point X (f ≫ j)) :
    (rebasePoint f j x).left ≫ pullback.fst X.X.hom (Spec.map f) = x.left :=
  pullback.lift_fst _ _ _

private theorem rebase_ext {X : Torsor R r} (f : R ⟶ S) (j : S ⟶ U)
    {x : Point ((pull f r).obj X) j} {y : Point X (f ≫ j)}
    (h : x.left ≫ pullback.fst X.X.hom (Spec.map f) = y.left) :
    x = rebasePoint f j y := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext (f := X.X.hom) (g := Spec.map f)
  · exact h.trans (rebase_fst _ _ _).symm
  · exact (Over.w x).trans (Over.w (rebasePoint f j y)).symm

private theorem rebase_surjective (X : Torsor R r) (f : R ⟶ S) (j : S ⟶ U) :
    Function.Surjective (rebasePoint (X := X) f j) := by
  intro x
  let y : Point X (f ≫ j) := Over.homMk (x.left ≫ pullback.fst X.X.hom (Spec.map f)) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, Spec.map_comp]
    exact congrArg (· ≫ Spec.map f) (Over.w x))
  exact ⟨y, (rebase_ext f j (x := x) (y := y) rfl).symm⟩

private theorem rebasePoint_map {X Y : Torsor S r} (a : X ⟶ Y) (g : S ⟶ T) (j : T ⟶ U)
    (x : Point X (g ≫ j)) :
    rebasePoint g j x ≫ (schemeIso ((pull g r).map a)).hom =
      rebasePoint g j (x ≫ (schemeIso a).hom) := by
  apply rebase_ext
  have h := X.pullbackPointsEquiv_map (Spec.map g) a (rebasePoint g j x)
  exact (congrArg CommaMorphism.left h).trans (congrArg (· ≫ (schemeIso a).hom.left)
    (rebase_fst g j x))

private theorem rebase_comp {X : Torsor R r} (f : R ⟶ S) (g : S ⟶ T) (j : T ⟶ U)
    (x : Point X (f ≫ g ≫ j))
    (a : ((pull g r).obj ((pull f r).obj X)).X ⟶ ((pull (f ≫ g) r).obj X).X)
    (ha : a.left ≫ pullback.fst X.X.hom (Spec.map (f ≫ g)) =
      pullback.fst ((pull f r).obj X).X.hom (Spec.map g) ≫ pullback.fst X.X.hom (Spec.map f)) :
    rebasePoint g j (rebasePoint f (g ≫ j) x) ≫ a = rebasePoint (f ≫ g) j x := by
  apply rebase_ext
  rw [Over.comp_left, Category.assoc, ha, ← Category.assoc, rebase_fst, rebase_fst]

variable {F : Realization.{u} r} (A : Transport F)

private theorem transport_id (P : Projective R r) :
    (schemeIso ((A.iso (𝟙 R)).hom.app P)).hom.left ≫
      (schemeIso ((F.functor R).map (unit P))).hom.left =
        pullback.fst ((F.functor R).obj P).X.hom (Spec.map (𝟙 R)) := by
  refine affine_ext ((pull (𝟙 R) r).obj ((F.functor R).obj P)) fun U j x => ?_
  obtain ⟨y, rfl⟩ := rebase_surjective _ (𝟙 R) j x
  have h : (rebasePoint (𝟙 R) j y ≫ (schemeIso ((A.iso (𝟙 R)).hom.app P)).hom) ≫
      (schemeIso ((F.functor R).map (unit P))).hom = y := by
    apply (F.point P j).injective
    rw [F.map_point, A.rebase_point]
    exact frame_id P j _
  rw [← Category.assoc, rebase_fst]
  exact congrArg CommaMorphism.left h

private theorem transport_comp (P : Projective R r) (f : R ⟶ S) (g : S ⟶ T)
    (a : ((pull g r).obj ((pull f r).obj ((F.functor R).obj P))).X ⟶
      ((pull (f ≫ g) r).obj ((F.functor R).obj P)).X)
    (ha : a.left ≫ pullback.fst ((F.functor R).obj P).X.hom (Spec.map (f ≫ g)) =
      pullback.fst ((pull f r).obj ((F.functor R).obj P)).X.hom (Spec.map g) ≫
        pullback.fst ((F.functor R).obj P).X.hom (Spec.map f)) :
    (schemeIso ((pull g r).map ((A.iso f).hom.app P))).hom.left ≫
      (schemeIso ((A.iso g).hom.app ((extend f r).obj P))).hom.left =
        a.left ≫
          (schemeIso ((A.iso (f ≫ g)).hom.app P)).hom.left ≫
            (schemeIso ((F.functor T).map (comp P f g))).hom.left := by
  refine affine_ext ((pull g r).obj ((pull f r).obj ((F.functor R).obj P))) fun U j z => ?_
  obtain ⟨y, rfl⟩ := rebase_surjective _ g j z
  obtain ⟨x, rfl⟩ := rebase_surjective _ f (g ≫ j) y
  let w := rebasePoint g j (rebasePoint f (g ≫ j) x)
  have h : (w ≫ (schemeIso ((pull g r).map ((A.iso f).hom.app P))).hom) ≫
      (schemeIso ((A.iso g).hom.app ((extend f r).obj P))).hom =
        ((w ≫ a) ≫
          (schemeIso ((A.iso (f ≫ g)).hom.app P)).hom) ≫
            (schemeIso ((F.functor T).map (comp P f g))).hom := by
    unfold w
    rw [rebasePoint_map, rebase_comp f g j x a ha]
    apply (F.point ((extend g r).obj ((extend f r).obj P)) j).injective
    rw [A.rebase_point, A.rebase_point, F.map_point, A.rebase_point]
    exact frame_comp P f g j _
  simp only [← Category.assoc]
  exact congrArg CommaMorphism.left h

/-- Coherence follows from the three affine frame properties. -/
theorem comparison_of (hr : RealizationStatement.{u}) (he : EquivalenceStatement.{u})
    (ht : TransportStatement.{u}) : ComparisonStatement.{u} := by
  intro r
  obtain ⟨F⟩ := hr r
  obtain ⟨A⟩ := ht r F
  exact ⟨{
    toRealization := F
    isEquivalence := he r F
    transport := A
    group_id := fun R => group_id R r _ (Spec.map_id R)
    group_comp := fun f g => group_comp r _ _ _ (Spec.map_comp f g).symm
    transport_id := transport_id A
    transport_comp := fun {R S T} P f g =>
      transport_comp A P f g
        (((F.functor R).obj P).pullbackComparison (Spec.map f) (Spec.map g)
          (Spec.map (f ≫ g)) (Spec.map_comp f g).symm).iso.hom
        (((F.functor R).obj P).pullbackComparison_hom_fst (Spec.map f) (Spec.map g)
          (Spec.map (f ≫ g)) (Spec.map_comp f g).symm)
    standard_point := standard_point F }⟩

/-- The affine frame equivalences respect scalar extension and the standard section. -/
theorem comparison : ComparisonStatement.{u} :=
  comparison_of realization equivalence transport

end Langlands.GroupScheme.GLFrame
