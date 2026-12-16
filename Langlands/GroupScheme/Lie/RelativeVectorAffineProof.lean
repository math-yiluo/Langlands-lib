import Langlands.GroupScheme.Lie.RelativeVectorAffine
import Langlands.GroupScheme.Lie.RelativeKernelSheaf
import Langlands.GroupScheme.Lie.VectorSchemeProof
import Langlands.AlgebraicGeometry.Picard.DualNumberBaseChange
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.AlgebraicGeometry.Sites.BigZariski

/-! # Affine comparison of relative Lie schemes -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Picard.DualNumberBaseChange
open Langlands.AlgebraicGeometry.AlgebraicSpace
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Lie

private def productOfTerminalBase {X Y Z : Scheme.{u}} (t : IsTerminal Z)
    (f : X ⟶ Z) (g : Y ⟶ Z) : pullback f g ≅ X ⨯ Y where
  hom := prod.lift (pullback.fst f g) (pullback.snd f g)
  inv := pullback.lift prod.fst prod.snd (t.hom_ext _ _)
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply prod.hom_ext <;> simp

/-- Base change of the integral dual numbers gives the absolute product because
the spectrum of the lifted integers is terminal. -/
theorem affineThickeningMap_isIso (A : Type u) [CommRing A] :
    IsIso (affineThickeningMap A) := by
  let k := ULift.{u} ℤ
  let : Algebra k A := ((algebraMap ℤ A).comp (ULift.ringEquiv (R := ℤ)).toRingHom).toAlgebra
  let e := productOfTerminalBase specULiftZIsTerminal
    (Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))
  have h : affineThickeningMap A = (affineIso k A).inv ≫ e.hom := by
    apply prod.hom_ext
    · rw [Category.assoc]
      exact (prod.lift_fst _ _).trans ((affineIso_inv_fst k A).symm.trans
        (congrArg ((affineIso k A).inv ≫ ·) (prod.lift_fst _ _).symm))
    · rw [Category.assoc]
      exact (prod.lift_snd _ _).trans ((affineIso_inv_snd k A).symm.trans
        (congrArg ((affineIso k A).inv ≫ ·) (prod.lift_snd _ _).symm))
  rw [h]
  infer_instance

namespace AffineLieChart

variable {R : CommRingCat.{u}}

private abbrev test (R : CommRingCat.{u}) (A : Type u) [CommRing A] [Algebra R A] :=
  (algSpec R).obj (op (CommAlgCat.of R A))

variable (R) (A : Type u) [CommRing A] [Algebra R A]

private def thickening : test R (DualNumber A) ≅ infinitesimal (test R A) := by
  let e := @asIso _ _ _ _ (affineThickeningMap A) (affineThickeningMap_isIso A)
  refine Over.isoMk e ?_
  change affineThickeningMap A ≫ prod.fst ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
    Spec.map (CommRingCat.ofHom (algebraMap R (DualNumber A)))
  rw [← Category.assoc, affineThickeningMap, prod.lift_fst, ← Spec.map_comp]
  rfl

private theorem proj :
    (thickening R A).hom ≫ infinitesimalProj (test R A) =
      (algSpec R).map (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom R A A)).op := by
  apply Over.OverMorphism.ext
  change affineThickeningMap A ≫ prod.fst = Spec.map (CommRingCat.ofHom
    (TrivSqZeroExt.inlAlgHom R A A).toRingHom)
  rw [affineThickeningMap, prod.lift_fst]
  rfl

private theorem zero :
    (algSpec R).map (CommAlgCat.ofHom (TrivSqZeroExt.fstHom R A A)).op ≫ (thickening R A).hom =
      infinitesimalZero (test R A) := by
  apply Over.OverMorphism.ext
  let z := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom (ULift.{u} ℤ)
    (ULift.{u} ℤ) (ULift.{u} ℤ)).toRingHom)
  change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R A A).toRingHom) ≫
      affineThickeningMap A = prod.lift (𝟙 _) (specULiftZIsTerminal.from _ ≫ z)
  apply prod.hom_ext
  · rw [Category.assoc, affineThickeningMap, prod.lift_fst, prod.lift_fst, ← Spec.map_comp,
      ← Spec.map_id]
    rfl
  · rw [Category.assoc, affineThickeningMap, prod.lift_snd, prod.lift_snd,
      specULiftZIsTerminal.hom_ext (specULiftZIsTerminal.from _)
        (Spec.map (CommRingCat.ofHom ((algebraMap ℤ A).comp
          (ULift.ringEquiv (R := ℤ)).toRingHom)))]
    unfold z
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl

variable {R A} {B : Type u} [CommRing B] [Algebra R B]

private theorem naturality (f : A →ₐ[R] B) :
    (thickening R B).hom ≫ infinitesimalMap ((algSpec R).map (CommAlgCat.ofHom f).op) =
      (algSpec R).map (CommAlgCat.ofHom (GeneralLinear.DualNumber.coefficientAlgMap f)).op ≫
        (thickening R A).hom := by
  apply Over.OverMorphism.ext
  change affineThickeningMap B ≫ prod.map (Spec.map (CommRingCat.ofHom f.toRingHom))
      (𝟙 dualSpec) = Spec.map (CommRingCat.ofHom
        (GeneralLinear.DualNumber.coefficientMap f.toRingHom)) ≫ affineThickeningMap A
  apply prod.hom_ext
  · simp only [affineThickeningMap, Category.assoc, prod.map_fst, prod.lift_fst_assoc,
      prod.lift_fst, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    apply TrivSqZeroExt.ext
    · rfl
    · exact (map_zero f).symm
  · simp only [affineThickeningMap, Category.assoc, prod.map_snd, Category.comp_id,
      prod.lift_snd, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    apply TrivSqZeroExt.ext
    · exact (map_intCast f z.fst.down).symm
    · exact (map_intCast f z.snd.down).symm

/-- Every affine chart of a scheme over the base factors through an algebra test. -/
private theorem dense (R : CommRingCat.{u}) :
    (algSpec R).IsCoverDense (Scheme.zariskiTopology.over (Spec R)) where
  is_cover T := by
    rw [GrothendieckTopology.mem_over_iff, Scheme.mem_grothendieckTopology_iff]
    refine ⟨T.left.affineCover, ?_⟩
    rintro Y f ⟨i⟩
    let W := Over.mk (T.left.affineCover.f i ≫ T.hom)
    let a : W ⟶ T := Over.homMk (T.left.affineCover.f i)
    obtain ⟨U, ⟨e⟩⟩ := (essImage_algSpec (G := W)).mpr
      (inferInstanceAs (IsAffine (T.left.affineCover.X i)))
    exact ⟨W, a, 𝟙 _, ⟨⟨U, e.inv, e.hom ≫ a, by simp⟩⟩, (Category.id_comp _).symm⟩

variable (G : GroupScheme (Spec R))

/-- Pull back a kernel element along the affine thickening isomorphism. -/
private def onKernel (A : Type u) [CommRing A] [Algebra R A] :
    relativeKernel G (test R A) ≃ Additive (lieKernel G A) := by
  refine Equiv.trans ?_ Additive.ofMul
  refine Equiv.subtypeEquiv (Iso.homCongr (thickening R A).symm (Iso.refl G.X)) ?_
  intro x
  change infinitesimalZero (test R A) ≫ x = 1 ↔
    (algSpec R).map (CommAlgCat.ofHom (TrivSqZeroExt.fstHom R A A)).op ≫
      (thickening R A).hom ≫ x ≫ 𝟙 G.X = 1
  rw [Category.comp_id, ← Category.assoc, zero]

private theorem onKernel_val (x : relativeKernel G (test R A)) :
    (onKernel G A x).toMul.val = (thickening R A).hom ≫ x.val := by
  change (thickening R A).hom ≫ x.val ≫ 𝟙 G.X = _
  rw [Category.comp_id]

private theorem onKernel_map (f : A →ₐ[R] B) (x : relativeKernel G (test R A)) :
    onKernel G B (relativeKernelMap G ((algSpec R).map (CommAlgCat.ofHom f).op) x) =
      Additive.ofMul (lieKernelMap G f (onKernel G A x).toMul) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [onKernel_val]
  change (thickening R B).hom ≫ infinitesimalMap ((algSpec R).map (CommAlgCat.ofHom f).op) ≫
    x.val = (lieKernelMap G f (onKernel G A x).toMul).val
  rw [← Category.assoc, naturality, Category.assoc, lieKernelMap_val, affineMap_apply, onKernel_val]

variable [IsAffineHom G.X.hom]

private def affineIsoOfPoints :
    (algSpec R).op ⋙ relativeKernelPresheaf G ≅
      (algSpec R).op ⋙ (schemeYoneda (Spec R)).obj (vectorScheme G) :=
  NatIso.ofComponents (fun A => (Equiv.ulift.trans
    ((onKernel G A.unop.unop).trans ((vectorPoints G A.unop.unop).trans Equiv.ulift.symm))).toIso)
    (by
      intro A B f
      apply ConcreteCategory.hom_ext
      intro x
      apply congrArg ULift.up
      exact (congrArg (vectorPoints G B.unop.unop)
        (onKernel_map G f.unop.unop.hom x.down)).trans
        (vectorPoints_naturality G f.unop.unop.hom (onKernel G A.unop.unop x.down)))

private abbrev represented (X : Over (Spec R)) :=
  (GrothendieckTopology.uliftYoneda.{u + 1} (Scheme.zariskiTopology.over (Spec R))).obj X

/-- Extend the isomorphism on affine tests by Zariski descent. -/
private def globalIso : relativeKernelPresheaf G ≅ (schemeYoneda (Spec R)).obj (vectorScheme G) := by
  have := dense R
  exact Functor.IsCoverDense.Types.presheafIso (G := algSpec R)
    (ℱ := relativeKernelSheaf G Scheme.zariskiTopology) (ℱ' := represented (vectorScheme G))
    (affineIsoOfPoints G)

private theorem globalIso_apply (x : relativeKernel G (test R A)) :
    ((globalIso G).hom.app (op (test R A)) (ULift.up x)).down =
      vectorPoints G A (onKernel G A x) := by
  have := dense R
  have h := Functor.IsCoverDense.Types.appHom_restrict
    (G := algSpec R) (ℱ := relativeKernelPresheaf G) (ℱ' := represented (vectorScheme G))
    (affineIsoOfPoints G).hom (Y := op (CommAlgCat.of R A)) (𝟙 _) (ULift.up x)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h
  exact congrArg ULift.down h

private def comparison (V : RelativeVector G) : vectorScheme G ≅ V.X :=
  ((schemeYoneda (Spec R)).preimageIso (V.yonedaIso ≪≫ globalIso G)).symm

/-- The inverse chart has a direct point formula with no inverse equivalences. -/
private theorem comparison_inv (V : RelativeVector G) (x : test R A ⟶ V.X) :
    x ≫ (comparison G V).inv = vectorPoints G A (onKernel G A (V.points _ x)) := by
  have h : (schemeYoneda (Spec R)).map (comparison G V).inv =
      V.yonedaIso.hom ≫ (globalIso G).hom := (schemeYoneda (Spec R)).map_preimage _
  exact (congrArg (fun k : (schemeYoneda (Spec R)).obj V.X ⟶
    (schemeYoneda (Spec R)).obj (vectorScheme G) =>
      (k.app (op (test R A)) (ULift.up x)).down) h).trans (globalIso_apply G (V.points _ x))

variable {G} (V : RelativeVector G)

private theorem chart : IsRelativeVectorChart V (comparison G V) := by
  intro A _ _ x
  have h : onKernel G A (V.points _ (vectorPoints G A x ≫ (comparison G V).hom)) = x := by
    apply (vectorPoints G A).injective
    rw [← comparison_inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h' := congrArg (fun y : Additive (lieKernel G A) => y.toMul.val) h
  rw [onKernel_val] at h'
  exact congrArg Over.Hom.left h'

private theorem unique (e : vectorScheme G ≅ V.X) (he : IsRelativeVectorChart V e) :
    e = comparison G V := by
  have h (A : Type u) [CommRing A] [Algebra R A] (x : test R A ⟶ vectorScheme G) :
      x ≫ e.hom = x ≫ (comparison G V).hom := by
    rw [← cancel_mono (comparison G V).inv, comparison_inv, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    obtain ⟨y, rfl⟩ := (vectorPoints G A).surjective x
    apply congrArg (vectorPoints G A)
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [onKernel_val]
    apply Over.OverMorphism.ext
    exact he A y
  apply Iso.ext
  exact (Category.id_comp e.hom).symm.trans ((h (functionAlgebra G) (𝟙 (vectorScheme G))).trans
    (Category.id_comp _))

private theorem action (g : AffinePoints G A) (x : test R A ⟶ V.X) :
    onKernel G A (V.points _ (V.adjointAction.act g x)) =
      G.adjoint A g (onKernel G A (V.points _ x)) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [onKernel_val, V.adjoint_spec, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
    ← Category.assoc, proj, adjoint_val, onKernel_val]
  rfl

private theorem equivariance (a : SchemeAction G (vectorScheme G)) (ha : RepresentsAdjoint G a)
    (T : Over (Spec R)) (g : T ⟶ G.X) (x : T ⟶ vectorScheme G) :
    a.act g x ≫ (comparison G V).hom = V.adjointAction.act g (x ≫ (comparison G V).hom) := by
  have := dense R
  apply (Equiv.ulift.{u + 1} (α := T ⟶ V.X)).symm.injective
  apply Functor.IsCoverDense.ext (algSpec R) (represented V.X) T
  rintro ⟨A⟩ f
  apply congrArg ULift.up
  change f ≫ a.act g x ≫ (comparison G V).hom = f ≫ V.adjointAction.act g (x ≫ (comparison G V).hom)
  rw [← Category.assoc, a.naturality, V.adjointAction.naturality, ← Category.assoc f x,
    ← cancel_mono (comparison G V).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    comparison_inv, action, ← ha, ← comparison_inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end AffineLieChart

open AffineLieChart

/-- The relative Lie functor over an affine base is represented by the affine
Lie scheme, uniquely with the specified point formula and compatibly with conjugation. -/
theorem relativeVectorAffine : RelativeVectorAffineStatement.{u} := by
  refine ⟨affineThickeningMap_isIso, ?_⟩
  intro R G _
  refine ⟨⟨RelativeVector.ofYonedaIso (X := vectorScheme G) inferInstance (globalIso G).symm⟩, ?_⟩
  intro V
  exact ⟨comparison G V, chart V, unique V, equivariance V⟩

end Langlands.GroupScheme.Lie
