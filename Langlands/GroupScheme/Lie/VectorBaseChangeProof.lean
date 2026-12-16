import Langlands.GroupScheme.Lie.VectorBaseChange
import Langlands.GroupScheme.Lie.VectorMapProof
import Langlands.GroupScheme.Lie.VectorSchemeProof
import Langlands.GroupScheme.Lie.RelativeVectorBaseChangeProof
import Langlands.AlgebraicGeometry.AffinePointGluing

/-! # Equivariant base change of affine Lie schemes -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.AffinePoints (over_hom_ext)

namespace Langlands.GroupScheme.Lie

set_option backward.isDefEq.respectTransparency false

variable (k K : Type u) [CommRing k] [CommRing K] [Algebra k K]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]

local notation "b₀" => algebraBaseMap k K
local notation "G_K" => Functor.obj (GroupScheme.baseChange b₀) G
local notation "SpecK" A:max => Functor.obj (algSpec (CommRingCat.of K)) (op (CommAlgCat.of K A))

attribute [local instance] vectorBaseChangeAffineHom

private theorem points_natural
    {R : CommRingCat.{u}} (H : GroupScheme (Spec R)) [IsAffineHom H.X.hom]
    {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (x : Additive (lieKernel H A)) :
    vectorPoints H B (lieKernelMapLinear H f x) =
      (algSpec R).map (CommAlgCat.ofHom f).op ≫ vectorPoints H A x :=
  vectorPoints_naturality H f x

private theorem exists_comparison :
    ∃ m : vectorScheme G_K ⟶ (Over.pullback b₀).obj (vectorScheme G),
      ∀ (A : Type u) [CommRing A] [Algebra k A] [Algebra K A] [IsScalarTower k K A]
        (x : Additive (lieKernel G_K A)),
        ((Over.mapPullbackAdj b₀).homEquiv (SpecK A) (vectorScheme G)).symm
            (vectorPoints G_K A x ≫ m) = (affineBaseTestIso k K A).hom ≫
          vectorPoints G A (kernelBaseChangeLinearEquiv k K G A x) := by
  obtain ⟨C, ⟨j⟩⟩ := (essImage_algSpec (G := vectorScheme G_K)).mpr
    (isAffine_of_isAffineHom (vectorScheme G_K).hom)
  let B := C.unop
  let i : SpecK B ≅ vectorScheme G_K := j
  let : Algebra k B := Algebra.compHom B (algebraMap k K)
  let : IsScalarTower k K B := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨v, hv⟩ := (vectorPoints G_K B).surjective i.hom
  refine ⟨i.inv ≫ (Over.mapPullbackAdj b₀).homEquiv (SpecK B) (vectorScheme G)
    ((affineBaseTestIso k K B).hom ≫ vectorPoints G B (kernelBaseChangeLinearEquiv k K G B v)), ?_⟩
  intro A _ _ _ _ x
  let f : B →ₐ[K] A := (algSpec.fullyFaithful.preimage (vectorPoints G_K A x ≫ i.inv)).unop.hom
  have hf : (algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom f).op =
      vectorPoints G_K A x ≫ i.inv := algSpec.fullyFaithful.map_preimage _
  have hx : lieKernelMapLinear G_K f v = x := by
    apply (vectorPoints G_K A).injective
    rw [points_natural, hv, hf, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, ← hf, Adjunction.homEquiv_naturality_left_symm,
    Equiv.symm_apply_apply, ← hx, kernelBaseChangeLinearEquiv_naturality, points_natural]
  apply Over.OverMorphism.ext
  simp only [Over.comp_left]
  change _ ≫ 𝟙 _ ≫ _ = 𝟙 _ ≫ _ ≫ _
  rw [Category.id_comp, Category.id_comp]
  rfl

private theorem isIso_of_pointwise {R : CommRingCat.{u}} {X Y : Over (Spec R)}
    [IsAffineHom X.hom] [IsAffineHom Y.hom] (m : X ⟶ Y)
    (h : ∀ (A : Type u) [CommRing A] [Algebra R A], Function.Bijective
      (fun x : (algSpec R).obj (op (CommAlgCat.of R A)) ⟶ X => x ≫ m)) : IsIso m := by
  obtain ⟨A, ⟨i⟩⟩ := (essImage_algSpec (G := X)).mpr (isAffine_of_isAffineHom X.hom)
  obtain ⟨B, ⟨j⟩⟩ := (essImage_algSpec (G := Y)).mpr (isAffine_of_isAffineHom Y.hom)
  obtain ⟨n, hn⟩ := (h B.unop).2 j.hom
  have hr : (j.inv ≫ n) ≫ m = 𝟙 Y := by
    rw [Category.assoc, show n ≫ m = j.hom from hn, Iso.inv_hom_id]
  refine ⟨j.inv ≫ n, ?_, hr⟩
  apply (cancel_epi i.hom).mp
  apply (h A.unop).1
  simp only [Category.assoc, hr, Category.comp_id]

private theorem exists_vectorBaseChange :
    ∃ e : vectorScheme G_K ≅ (Over.pullback b₀).obj (vectorScheme G),
      IsVectorBaseChange k K G e := by
  obtain ⟨m, hm⟩ := exists_comparison k K G
  have : IsAffineHom ((Over.pullback b₀).obj (vectorScheme G)).hom := by
    change IsAffineHom (pullback.snd (vectorScheme G).hom b₀)
    infer_instance
  have hi : IsIso m := by
    apply isIso_of_pointwise
    intro A _ _
    let : Algebra k A := Algebra.compHom A (algebraMap k K)
    let : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq' rfl
    apply (Function.Bijective.of_comp_iff _ (vectorPoints G_K A).bijective).mp
    apply (Function.Bijective.of_comp_iff'
      ((Over.mapPullbackAdj b₀).homEquiv (SpecK A) (vectorScheme G)).symm.bijective _).mp
    let e := (kernelBaseChangeLinearEquiv k K G A).toEquiv.trans ((vectorPoints G A).trans
      (Iso.homCongr (affineBaseTestIso k K A).symm (Iso.refl _)))
    suffices ((Over.mapPullbackAdj b₀).homEquiv (SpecK A) (vectorScheme G)).symm ∘
        (fun x : SpecK A ⟶ vectorScheme G_K => x ≫ m) ∘ vectorPoints G_K A = ⇑e by
      rw [this]
      exact e.bijective
    funext x
    simp only [Function.comp_apply, hm, e, Equiv.trans_apply, LinearEquiv.coe_toEquiv,
      Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom, Category.comp_id]
  refine ⟨asIso m, ?_⟩
  intro A _ _ _ _ x
  have h := congrArg CommaMorphism.left (hm A x)
  change ((vectorPoints G_K A x).left ≫ m.left) ≫ pullback.fst (vectorScheme G).hom b₀ =
    𝟙 _ ≫ _ at h
  rw [Category.assoc, Category.id_comp] at h
  exact h

variable {k K G} in
/-- The first projection formula in the slice over the original base. -/
theorem IsVectorBaseChange.homEquiv {e : vectorScheme G_K ≅ (Over.pullback b₀).obj (vectorScheme G)}
    (he : IsVectorBaseChange k K G e) (A : Type u) [CommRing A] [Algebra k A] [Algebra K A]
    [IsScalarTower k K A] (x : Additive (lieKernel G_K A)) :
    ((Over.mapPullbackAdj b₀).homEquiv (SpecK A) (vectorScheme G)).symm
        (vectorPoints G_K A x ≫ e.hom) = (affineBaseTestIso k K A).hom ≫
      vectorPoints G A (kernelBaseChangeLinearEquiv k K G A x) := by
  apply Over.OverMorphism.ext
  change ((vectorPoints G_K A x).left ≫ e.hom.left) ≫ pullback.fst (vectorScheme G).hom b₀ =
    𝟙 _ ≫ _
  rw [Category.assoc, Category.id_comp]
  exact he A x

private theorem hom_ext_on_vectors {Y : Over (Spec (CommRingCat.of K))}
    {f g : vectorScheme G_K ⟶ Y}
    (h : ∀ (A : Type u) [CommRing A] [Algebra k A] [Algebra K A] [IsScalarTower k K A]
      (x : Additive (lieKernel G_K A)), vectorPoints G_K A x ≫ f = vectorPoints G_K A x ≫ g) :
    f = g := by
  apply over_hom_ext
  intro A _ _ x
  let : Algebra k A := Algebra.compHom A (algebraMap k K)
  let : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨v, hv⟩ := (vectorPoints G_K A).surjective x
  rw [← hv]
  exact h A v

/-- The unique isomorphism that projects to the underlying dual-number point. -/
def vectorBaseChangeIso : vectorScheme G_K ≅ (Over.pullback b₀).obj (vectorScheme G) :=
  (exists_vectorBaseChange k K G).choose

/-- The canonical isomorphism satisfies the affine chart condition. -/
theorem vectorBaseChangeIso_spec : IsVectorBaseChange k K G (vectorBaseChangeIso k K G) :=
  (exists_vectorBaseChange k K G).choose_spec

/-- Projection of the comparison on any tower of test algebras. -/
theorem vectorBaseChangeIso_fst (A : Type u) [CommRing A] [Algebra k A] [Algebra K A]
    [IsScalarTower k K A] (x : Additive (lieKernel G_K A)) :
    (vectorPoints G_K A x).left ≫ (vectorBaseChangeIso k K G).hom.left ≫
        pullback.fst (vectorScheme G).hom b₀ =
      (vectorPoints G A (kernelBaseChangeLinearEquiv k K G A x)).left :=
  vectorBaseChangeIso_spec k K G A x

/-- The projection condition determines the isomorphism. -/
theorem vectorBaseChangeIso_unique (e : vectorScheme G_K ≅ (Over.pullback b₀).obj (vectorScheme G))
    (he : IsVectorBaseChange k K G e) : e = vectorBaseChangeIso k K G := by
  apply Iso.ext
  apply hom_ext_on_vectors k K G
  intro A _ _ _ _ x
  apply ((Over.mapPullbackAdj b₀).homEquiv (SpecK A) (vectorScheme G)).symm.injective
  rw [he.homEquiv, (vectorBaseChangeIso_spec k K G).homEquiv]

/-- Scaling by the image of a base scalar agrees with pulling back the scaling map. -/
theorem vectorBaseChangeIso_scale (c : k) :
    vectorScale G_K (algebraMap k K c) ≫ (vectorBaseChangeIso k K G).hom =
      (vectorBaseChangeIso k K G).hom ≫ (Over.pullback b₀).map (vectorScale G c) := by
  apply hom_ext_on_vectors k K G
  intro A _ _ _ _ x
  have he := vectorBaseChangeIso_spec k K G
  apply ((Over.mapPullbackAdj b₀).homEquiv (SpecK A) (vectorScheme G)).symm.injective
  rw [← Category.assoc, vectorPoints_vectorScale, he.homEquiv, ← Category.assoc,
    Adjunction.homEquiv_naturality_right_symm, he.homEquiv, Category.assoc,
    vectorPoints_vectorScale, LinearEquiv.map_smul, ← IsScalarTower.algebraMap_apply k K A]

private theorem equivariant_on_vectors
    {e : vectorScheme G_K ≅ (Over.pullback b₀).obj (vectorScheme G)}
    (he : IsVectorBaseChange k K G e)
    {a : SchemeAction G (vectorScheme G)} {a' : SchemeAction G_K (vectorScheme G_K)}
    (ha : RepresentsAdjoint G a) (ha' : RepresentsAdjoint G_K a')
    (A : Type u) [CommRing A] [Algebra k A] [Algebra K A] [IsScalarTower k K A]
    (g : AffinePoints G_K A) (x : Additive (lieKernel G_K A)) :
    a'.act g (vectorPoints G_K A x) ≫ e.hom =
      (pullAction b₀ a).act g (vectorPoints G_K A x ≫ e.hom) := by
  apply ((Over.mapPullbackAdj b₀).homEquiv (SpecK A) (vectorScheme G)).symm.injective
  rw [ha' A, he.homEquiv, pullAction_apply, he.homEquiv,
    kernelBaseChangeLinearEquiv_adjoint, ← ha A, SchemeAction.naturality]
  have hg : (affineBaseTestIso k K A).hom ≫ affineBaseChangeEquiv k K G A g =
      GroupScheme.baseChangePointsEquiv b₀ G (SpecK A) g := by
    change (affineBaseTestIso k K A).hom ≫ (affineBaseTestIso k K A).inv ≫ _ = _
    rw [Iso.hom_inv_id_assoc]
    rfl
  rw [hg]

variable {k K G} in
/-- The point specifications of the two adjoint actions imply equivariance of
any comparison on all scheme tests. -/
theorem IsVectorBaseChange.equivariant
    {e : vectorScheme G_K ≅ (Over.pullback b₀).obj (vectorScheme G)}
    (he : IsVectorBaseChange k K G e)
    {a : SchemeAction G (vectorScheme G)} {a' : SchemeAction G_K (vectorScheme G_K)}
    (ha : RepresentsAdjoint G a) (ha' : RepresentsAdjoint G_K a') :
    PullEquivariant b₀ a a' e := by
  intro Z g x
  apply over_hom_ext
  intro A _ _ z
  let : Algebra k A := Algebra.compHom A (algebraMap k K)
  let : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨v, hv⟩ := (vectorPoints G_K A).surjective (z ≫ x)
  rw [← Category.assoc, SchemeAction.naturality, SchemeAction.naturality,
    ← Category.assoc, ← hv]
  exact equivariant_on_vectors k K G he ha ha' A (z ≫ g) v

/-- The base change isomorphism intertwines the adjoint actions on every scheme test. -/
theorem vectorBaseChangeIso_equivariant (a : VectorActions G) (a' : VectorActions G_K) :
    PullEquivariant b₀ a.adjointAction a'.adjointAction (vectorBaseChangeIso k K G) :=
  (vectorBaseChangeIso_spec k K G).equivariant a.adjoint_spec a'.adjoint_spec

/-- Canonical equivariant base change for affine Lie schemes over arbitrary rings. -/
theorem vectorBaseChange_spec : VectorBaseChangeStatement.{u} := by
  intro k K _ _ _ G _
  exact ⟨vectorBaseChangeIso k K G, vectorBaseChangeIso_spec k K G,
    vectorBaseChangeIso_unique k K G, vectorBaseChangeIso_scale k K G,
    vectorBaseChangeIso_equivariant k K G⟩

end Langlands.GroupScheme.Lie
