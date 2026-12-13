import Langlands.Geometry.FormalGroup.FiniteDieudonneStatement
import Langlands.GroupScheme.HomScheme.FiniteSourceHom
import Langlands.GroupScheme.Absolute.BorelFieldExtensionMaximality

/-! # Scalar extension of the Hopf coordinates used by primitive covectors -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct CategoryTheory.MonObj

universe u

namespace Langlands.DieudonneCovectors

open GroupScheme.AffineCoordinates GroupScheme.HomScheme GroupScheme.HomScheme.FiniteSource
  GroupScheme.BorelFieldExtension

private theorem coordEquiv_naturality {k K : Type u} [Field k] [Field K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffine H.X.left]
    (f : H.X.left ⟶ G.X.left) (a : hopfAlgebra G →+* hopfAlgebra H)
    (h : Spec.map (CommRingCat.ofHom a) ≫ (schemeIso G).hom = (schemeIso H).hom ≫ f)
    (x : hopfAlgebra G) :
    a x = coordEquiv H (f.appTop ((coordEquiv G).symm x)) := by
  have h' := congrArg (fun g => Scheme.Hom.appTop g ((coordEquiv G).symm x)) h
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h'
  rw [coordEquiv_apply, ← h']
  have he : (schemeIso G).hom.appTop ((coordEquiv G).symm x) =
      (Scheme.ΓSpecIso (CommRingCat.of (hopfAlgebra G))).inv x := by
    have he := (coordEquiv G).apply_symm_apply x
    rw [coordEquiv_apply] at he
    exact (Iso.hom_inv_id_apply _ _).symm.trans (congrArg _ he)
  rw [he, specMap_appTop_inv, Iso.inv_hom_id_apply]
  rfl

variable (p : ℕ) (k K : Type u) [Field k] [Field K] [Algebra k K]

local notation "PG" => FinitePGroupScheme p k
local notation "A[" T "]" => hopfAlgebra (CommGroupScheme.toGrp (FinitePGroupScheme.G T))

private def primitiveSpecIso (T : PG) :
    (hopfSpec (CommRingCat.of K)).obj (op A[T.baseChange K]) ≅
      (hopfSpec (CommRingCat.of K)).obj (op (GroupScheme.HopfCoordinates.scalarExtension k K A[T])) :=
  hopfSpecIso (T.baseChange K).G.toGrp ≪≫
    (GroupScheme.baseChange (specBase k K)).mapIso (hopfSpecIso T.G.toGrp).symm ≪≫
    GroupScheme.HopfCoordinates.baseChangeSpecIso k K A[T]

/-- The bialgebra equivalence from scalar extension of the chosen Hopf coordinates
onto the chosen Hopf coordinates of the actual base change. -/
def primitiveCoordinateEquiv (T : PG) : (K ⊗[k] A[T]) ≃ₐc[K] A[T.baseChange K] :=
  CommHopfAlgCat.ofIso (hopfSpec.fullyFaithful.preimageIso (primitiveSpecIso p k K T)).unop

private theorem primitiveCoordinateEquiv_spec (T : PG) :
    Spec.map (CommRingCat.ofHom (primitiveCoordinateEquiv p k K T).toAlgEquiv.toRingEquiv.toRingHom) =
      (primitiveSpecIso p k K T).hom.hom.hom.left := by
  let F : GroupScheme (Spec (CommRingCat.of K)) ⥤ Scheme.{u} :=
    Grp.forget (Over (Spec (CommRingCat.of K))) ⋙ Over.forget _
  exact congrArg F.map (hopfSpec.fullyFaithful.map_preimage (primitiveSpecIso p k K T).hom)

private theorem primitiveCoordinateEquiv_fst (T : PG) :
    Spec.map (CommRingCat.ofHom
      ((primitiveCoordinateEquiv p k K T).toAlgEquiv.toRingEquiv.toRingHom.comp
        (Algebra.TensorProduct.includeRight : A[T] →ₐ[k] K ⊗[k] A[T]).toRingHom)) ≫
        (schemeIso T.G.toGrp).hom =
      (schemeIso (T.baseChange K).G.toGrp).hom ≫ pullback.fst T.G.X.hom (specBase k K) := by
  let e := (hopfSpecIso T.G.toGrp).inv
  let b := specBase k K
  have h := primitiveCoordinateEquiv_spec p k K T
  change Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
    A[T] →ₐ[k] K ⊗[k] A[T]).toRingHom ≫ CommRingCat.ofHom
      (primitiveCoordinateEquiv p k K T).toAlgEquiv.toRingEquiv.toRingHom) ≫ _ = _
  rw [Spec.map_comp, h, Category.assoc]
  change ((schemeIso (T.baseChange K).G.toGrp).hom ≫
      ((GroupScheme.baseChange b).map e).hom.hom.left ≫ (tensorIso (R := k) A[T] K).hom) ≫ _ ≫ _ = _
  rw [Category.assoc, Category.assoc, tensorIso_hom_includeRight_assoc]
  erw [baseChange_map_left_fst_assoc b e]
  change _ ≫ _ ≫ (schemeIso T.G.toGrp).inv ≫ (schemeIso T.G.toGrp).hom = _
  rw [Iso.inv_hom_id, Category.comp_id]

/-- On `1 ⊗ a`, extension is pullback along the first projection, in the chosen coordinates. -/
theorem primitiveCoordinateEquiv_one_tmul (T : PG) (a : A[T]) :
    primitiveCoordinateEquiv p k K T (1 ⊗ₜ[k] a) =
      coordEquiv (T.baseChange K).G.toGrp
        ((pullback.fst T.G.X.hom (specBase k K)).appTop ((coordEquiv T.G.toGrp).symm a)) :=
  coordEquiv_naturality (G := T.G.toGrp) (H := (T.baseChange K).G.toGrp)
    (pullback.fst T.G.X.hom (specBase k K)) _ (primitiveCoordinateEquiv_fst p k K T) a

private theorem coordEquiv_pullback {L : Type u} [Field L]
    {G H : GroupScheme (Spec (CommRingCat.of L))} [IsAffine G.X.left] [IsAffine H.X.left]
    (f : H ⟶ G) (a : hopfAlgebra G) :
    (GroupScheme.AffineHopfMorphism.pullback f).hom a =
      coordEquiv H (f.hom.hom.left.appTop ((coordEquiv G).symm a)) := by
  refine coordEquiv_naturality (G := G) (H := H) f.hom.hom.left
    (GroupScheme.AffineHopfMorphism.pullback f).hom.toAlgHom.toRingHom ?_ a
  let F : GroupScheme (Spec (CommRingCat.of L)) ⥤ Scheme.{u} :=
    Grp.forget (Over (Spec (CommRingCat.of L))) ⋙ Over.forget _
  change F.map ((hopfSpec (CommRingCat.of L)).map (GroupScheme.AffineHopfMorphism.pullback f).op) ≫
    F.map (hopfSpecIso G).hom = F.map (hopfSpecIso H).hom ≫ F.map f
  rw [GroupScheme.AffineHopfMorphism.pullback_map]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_map, Category.comp_id]

private theorem appTop_square {X Y Z W : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ W)
    (i : X ⟶ Z) (j : Z ⟶ W) (h : f ≫ g = i ≫ j) (x : Γ(W, ⊤)) :
    f.appTop (g.appTop x) = i.appTop (j.appTop x) := by
  have he := congrArg (fun m => Scheme.Hom.appTop m x) h
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using he

/-- Pulling a coordinate back along a homomorphism commutes with extending the field. -/
theorem primitiveCoordinateEquiv_naturality (T U : PG) (f : T.G ⟶ U.G) (a : A[U]) :
    (GroupScheme.AffineHopfMorphism.pullback
      (CommGroupScheme.groupHom (G := (T.baseChange K).G) (H := (U.baseChange K).G)
        ((CommGroupScheme.baseChange (specBase k K)).map f))).hom
          (primitiveCoordinateEquiv p k K U (1 ⊗ₜ[k] a)) =
    primitiveCoordinateEquiv p k K T (1 ⊗ₜ[k]
      (GroupScheme.AffineHopfMorphism.pullback (CommGroupScheme.groupHom f)).hom a) := by
  rw [primitiveCoordinateEquiv_one_tmul, primitiveCoordinateEquiv_one_tmul,
    coordEquiv_pullback, coordEquiv_pullback, RingEquiv.symm_apply_apply,
    RingEquiv.symm_apply_apply]
  apply congrArg (coordEquiv (T.baseChange K).G.toGrp)
  exact appTop_square _ _ _ _
    (baseChange_map_left_fst (specBase k K) (CommGroupScheme.groupHom f)) _

end Langlands.DieudonneCovectors
