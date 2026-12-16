import Langlands.GroupScheme.GLFrame.Recognition
import Langlands.Algebra.Modules.FaithfullyFlatHomDescentProof

/-! # Unique descent of a comparison of two frame systems -/

noncomputable section
universe u
open CategoryTheory
open scoped TensorProduct ChangeOfRings

namespace Langlands.GroupScheme.GLFrame

set_option backward.isDefEq.respectTransparency false

variable {R : CommRingCat.{u}} {r : ℕ} {P Q : Projective R r}

/-- Coordinates of a vector from the base after a further extension of scalars. -/
private lemma restrict_symm_unit {S T : CommRingCat.{u}} {f : R ⟶ S} {t : R ⟶ T}
    (g : S ⟶ T) (h : f ≫ g = t) (b : Frame P f) (m : P.M) (i : Fin r) :
    (h ▸ restrict g b : Frame P t).symm ((1 : T) ⊗ₜ[R,t.hom] m) i =
      g.hom (b.symm ((1 : S) ⊗ₜ[R,f.hom] m) i) := by
  subst t
  let := g.hom.toAlgebra
  change TensorProduct.piScalarRight S T T (Fin r)
    ((ModuleCat.extendScalars g.hom).map b.toModuleIso.inv
      ((ModuleCat.extendScalarsComp f.hom g.hom).hom.app P.M
        ((1 : T) ⊗ₜ[R,g.hom.comp f.hom] m))) i = _
  rw [ModuleCat.extendScalarsComp_hom_app_one_tmul, ModuleCat.ExtendScalars.map_tmul]
  rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  simp only [Algebra.smul_def, mul_one]
  rfl

variable {A S : CommAlgCat.{u} R} {C : Cocycle A r}

/-- Coefficients with the scalar action used by `ModuleCat.extendScalars`. -/
private abbrev coeff (A : CommAlgCat.{u} R) :=
  (ModuleCat.restrictScalars (test A).hom).obj (ModuleCat.of A A)

private def coeffMap (x : A ⟶ S) : coeff A →ₗ[R] coeff S where
  toFun := x.hom
  map_add' := map_add x.hom
  map_smul' t a := (map_mul x.hom (algebraMap R A t) a).trans
    (congrArg (· * x.hom a) (x.hom.commutes t))

private lemma coeffMap_tmul (x : A ⟶ S) (a : A) (m : P.M) :
    (coeffMap x).rTensor P.M (a ⊗ₜ[R,(test A).hom] m) =
      x.hom a ⊗ₜ[R,(test S).hom] m := rfl

/-- Inverse coordinates commute with applying the algebra map to coefficients. -/
private lemma coordinates_natural (b : Solution C P) (x : A ⟶ S)
    (z : coeff A ⊗[R] P.M) (i : Fin r) :
    (b.frame x).symm ((coeffMap x).rTensor P.M z) i =
      x.hom ((b.frame (𝟙 A)).symm z i) := by
  have hunit (m : P.M) : (b.frame x).symm ((1 : S) ⊗ₜ[R,(test S).hom] m) i =
      x.hom ((b.frame (𝟙 A)).symm ((1 : A) ⊗ₜ[R,(test A).hom] m) i) := by
    have h := b.natural x (𝟙 A)
    rw [Category.id_comp] at h
    rw [h]
    exact restrict_symm_unit _ (test_comp x) _ _ _
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, Pi.add_apply, hz, hw]
  | tmul a m =>
    change (b.frame x).symm (x.hom a ⊗ₜ[R,(test S).hom] m) i =
      x.hom ((b.frame (𝟙 A)).symm (a ⊗ₜ[R,(test A).hom] m) i)
    have h (T : CommAlgCat.{u} R) (t : T) : t ⊗ₜ[R,(test T).hom] m =
        t • ((1 : T) ⊗ₜ[R,(test T).hom] m : (ModuleCat.extendScalars (test T).hom).obj P.M) := by
      rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
    rw [h A, h S, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, hunit]
    simp only [smul_eq_mul, map_mul]

/-- The only possible comparison at a point of the cover. -/
private def comparison (b : Solution C P) (d : Solution C Q) (x : A ⟶ S) :
    (ModuleCat.extendScalars (test S).hom).obj P.M ≅
      (ModuleCat.extendScalars (test S).hom).obj Q.M :=
  ((b.frame x).symm.trans (d.frame x)).toModuleIso

private lemma comparison_natural (b : Solution C P) (d : Solution C Q) (x : A ⟶ S)
    (m : P.M) :
    (comparison b d x).hom ((1 : S) ⊗ₜ[R,(test S).hom] m) =
      (coeffMap x).rTensor Q.M ((comparison b d (𝟙 A)).hom ((1 : A) ⊗ₜ[R,(test A).hom] m)) := by
  apply (d.frame x).symm.injective
  funext i
  rw [coordinates_natural]
  change (d.frame x).symm (d.frame x ((b.frame x).symm _)) i =
    x.hom ((d.frame (𝟙 A)).symm (d.frame (𝟙 A) ((b.frame (𝟙 A)).symm _)) i)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  simpa only [coeffMap_tmul (P := P), map_one] using
    coordinates_natural b x ((1 : A) ⊗ₜ[R,(test A).hom] m) i

private lemma comparison_eq (b : Solution C P) (d : Solution C Q) (x y : A ⟶ S) :
    comparison b d x = comparison b d y := by
  apply Iso.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change d.frame x ((b.frame x).symm z) = d.frame y ((b.frame y).symm z)
  rw [d.transition x y, b.transition x y]
  simp only [act, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
    LinearEquiv.apply_symm_apply]

private def fromCoeff (S : CommAlgCat.{u} R) : coeff S →ₗ[R] S where
  toFun := id
  map_add' _ _ := rfl
  map_smul' r a := (Algebra.smul_def (A := S) r a).symm

private def toCoeff (S : CommAlgCat.{u} R) : S →ₗ[R] coeff S where
  toFun := id
  map_add' _ _ := rfl
  map_smul' r a := Algebra.smul_def r a

/-- Identify the restricted coefficient module of the overlap with the tensor of the two copies. -/
private def splitCoeff (A : CommAlgCat.{u} R) :
    coeff (CommAlgCat.of R (A ⊗[R] A)) →ₗ[R] coeff A ⊗[R] coeff A :=
  (TensorProduct.map (toCoeff A) (toCoeff A)).comp (fromCoeff _)

/-- Equality on the two copies of the cover gives the canonical coaction equation. -/
private lemma compatible (b : Solution C P) (d : Solution C Q) :
    let f := (test A).hom
    let e := comparison b d (𝟙 A)
    let F := ModuleCat.extendScalars.{u,u,u} f
    let G := ModuleCat.restrictScalars.{u} f
    let η := (ModuleCat.extendRestrictScalarsAdj.{u} f).unit
    e.hom ≫ F.map (η.app Q.M) = F.map (η.app P.M) ≫ F.map (G.map e.hom) := by
  intro f e F G η
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  let T := CommAlgCat.of R (A ⊗[R] A)
  let ι₁ : A ⟶ T := CommAlgCat.ofHom _root_.Algebra.TensorProduct.includeLeft
  let ι₂ : A ⟶ T := CommAlgCat.ofHom _root_.Algebra.TensorProduct.includeRight
  let split : coeff T ⊗[R] Q.M →ₗ[R] coeff A ⊗[R] (coeff A ⊗[R] Q.M) :=
    (TensorProduct.assoc R (coeff A) (coeff A) Q.M).toLinearMap.comp
      ((splitCoeff A).rTensor Q.M)
  have left (z : coeff A ⊗[R] Q.M) :
      F.map (η.app Q.M) z = split ((coeffMap ι₁).rTensor Q.M z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a q => rfl
    | add z w hz hw => simp only [map_add, hz, hw]
  have right (z : coeff A ⊗[R] Q.M) :
      split ((coeffMap ι₂).rTensor Q.M z) = (1 : A) ⊗ₜ[R,f] z := by
    induction z using TensorProduct.inductionOn with
    | tmul a q => rfl
    | add z w hz hw => simp only [map_add, TensorProduct.tmul_add, hz, hw]
  change F.map (η.app Q.M) (e.hom ((1 : A) ⊗ₜ[R,f] m)) =
    (1 : A) ⊗ₜ[R,f] (show coeff A ⊗[R] Q.M from e.hom ((1 : A) ⊗ₜ[R,f] m))
  rw [left, ← right, ← comparison_natural, ← comparison_natural, comparison_eq b d ι₁ ι₂]

private lemma mapFrame_iff (b : Solution C P) (d : Solution C Q) (x : A ⟶ S)
    (e : P ⟶ Q) :
    mapFrame e (b.frame x) = d.frame x ↔
      (ModuleCat.extendScalars (test S).hom).mapIso (iso e) = comparison b d x := by
  constructor
  · intro h
    apply Iso.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change ((ModuleCat.extendScalars (test S).hom).map (iso e).hom) z =
      d.frame x ((b.frame x).symm z)
    rw [← h]
    change _ = ((ModuleCat.extendScalars (test S).hom).map (iso e).hom)
      (b.frame x ((b.frame x).symm z))
    rw [LinearEquiv.apply_symm_apply]
  · intro h
    apply LinearEquiv.ext
    intro v
    change ((ModuleCat.extendScalars (test S).hom).mapIso (iso e)).hom (b.frame x v) = _
    rw [h]
    change d.frame x ((b.frame x).symm (b.frame x v)) = _
    rw [LinearEquiv.symm_apply_apply]

/-- The unique isomorphism carrying one solution of a fixed GL cocycle to another. -/
theorem recognition : RecognitionStatement.{u} := by
  intro R r A hf C P Q b d
  obtain ⟨e, he, hu⟩ := Langlands.Algebra.Modules.faithfullyFlatModuleIsoDescent
    R A (test A).hom hf P.M Q.M (comparison b d (𝟙 A)) (compatible b d)
  refine ⟨e, ?_, ?_⟩
  · intro S x
    apply (mapFrame_iff b d x e).mpr
    apply Iso.ext
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    rw [comparison_natural, ← he]
    change (1 : S) ⊗ₜ[R,(test S).hom] e.hom m =
      (coeffMap x).rTensor Q.M ((1 : A) ⊗ₜ[R,(test A).hom] e.hom m)
    rw [coeffMap_tmul (P := Q), map_one]
  · intro e' h
    exact hu (iso e') ((mapFrame_iff b d (𝟙 A) e').mp (h A (𝟙 A)))

end Langlands.GroupScheme.GLFrame
