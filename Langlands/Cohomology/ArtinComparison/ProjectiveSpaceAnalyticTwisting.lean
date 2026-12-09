import Langlands.Cohomology.ArtinComparison.ComplexClosedQuotient
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticStalkGeneration
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalSheafTensor
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackAlgebraIso
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorIso
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAssociatorRingedSpace
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorUnitSections

/-! # Twisting holomorphic modules on complex projective space -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Ample Stacks.AmpleProjectiveImmersion
open Stacks.SheafOfModules.TensorStalkRingedSpace (stalkMapL tensorStalkIso tensorStalkIso_natural)

namespace Langlands.Cohomology.ArtinComparison

attribute [local implicit_reducible] TopCat.Sheaf

local notation "P" n => complexProjectiveSpace n complexBasePoint

/-- Tensor product of holomorphic modules. -/
def complexAnalyticTensor (R : Over (Spec (.of ℂ))) :
    SheafOfModules (complexHolomorphicRings R) ⥤ SheafOfModules (complexHolomorphicRings R) ⥤
      SheafOfModules (complexHolomorphicRings R) :=
  Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0}
    (⟨(complexHolomorphicSheaf R).presheaf, (complexHolomorphicSheaf R).property⟩ :
      CategoryTheory.Sheaf (Opens.grothendieckTopology (complexPoints R)) CommRingCat)

private abbrev projectiveTwist (n : ℕ) (d : ℤ) : (P n).left.Modules :=
  tensorPowModule (projectiveSpaceOver n complexBasePoint.left)
    (projectiveSpaceTwistingSheaf n complexBasePoint.left) d

/-- The analytification of the algebraic hyperplane twist of degree `d`. -/
abbrev complexProjectiveAnalyticTwistLine (n : ℕ) (d : ℤ) :=
  (complexModuleAnalytification (P n)).obj (projectiveTwist n d)

/-- Twisting by degree `d` tensors a holomorphic module with the analytification of `𝒪(d)`. -/
abbrev complexProjectiveAnalyticTwist (n : ℕ) (d : ℤ) :=
  (complexAnalyticTensor (P n)).flip.obj (complexProjectiveAnalyticTwistLine n d)

local notation "Tw[" n ", " d "]" => complexProjectiveAnalyticTwist n d

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication of analytified hyperplane twists adds their exponents. -/
def complexProjectiveAnalyticTwistLineAddIso (n : ℕ) (a b : ℤ) :
    ((complexAnalyticTensor (P n)).obj (complexProjectiveAnalyticTwistLine n a)).obj
      (complexProjectiveAnalyticTwistLine n b) ≅
      complexProjectiveAnalyticTwistLine n (a + b) :=
  (Stacks.PullbackTensor.pullbackTensorSheafObjIso (complexAnalytificationMap (P n))
    (projectiveTwist n a) (projectiveTwist n b)).symm ≪≫
  (complexModuleAnalytification (P n)).mapIso
    (tensorPowModuleAddIso (projectiveSpaceOver n complexBasePoint.left)
      (projectiveSpaceTwistingSheaf n complexBasePoint.left) a b)

set_option backward.isDefEq.respectTransparency false in
/-- The analytification of the degree zero twist is the holomorphic structure sheaf. -/
def complexProjectiveAnalyticTwistLineZeroIso (n : ℕ) :
    complexProjectiveAnalyticTwistLine n 0 ≅ SheafOfModules.unit (complexHolomorphicRings (P n)) :=
  (complexModuleAnalytification (P n)).mapIso
    (tensorPowModuleZeroIso (projectiveSpaceOver n complexBasePoint.left)
      (projectiveSpaceTwistingSheaf n complexBasePoint.left)) ≪≫
  Stacks.PullbackAlgebra.pullbackUnitIso (complexAnalytificationMap (P n))

set_option backward.isDefEq.respectTransparency false in
/-- Twisting successively by `a` and `b` is isomorphic to twisting by `a + b`. -/
def complexProjectiveAnalyticTwistAddIso (n : ℕ) (a b : ℤ)
    (F : SheafOfModules (complexHolomorphicRings (P n))) :
    Tw[n, b].obj (Tw[n, a].obj F) ≅ Tw[n, a + b].obj F :=
  Stacks.SheafOfModules.TensorStalkRingedSpace.tensorSheafAssociator (complexRingedSpace (P n))
    F (complexProjectiveAnalyticTwistLine n a) (complexProjectiveAnalyticTwistLine n b) ≪≫
  ((complexAnalyticTensor (P n)).obj F).mapIso (complexProjectiveAnalyticTwistLineAddIso n a b)

set_option backward.isDefEq.respectTransparency false in
/-- Twisting by zero is isomorphic to the identity on holomorphic modules. -/
def complexProjectiveAnalyticTwistZeroIso (n : ℕ)
    (F : SheafOfModules (complexHolomorphicRings (P n))) : Tw[n, 0].obj F ≅ F :=
  ((complexAnalyticTensor (P n)).obj F).mapIso (complexProjectiveAnalyticTwistLineZeroIso n) ≪≫
  SheafOfModules.tensorSheafUnitRightIso (complexRingedSpace (P n)) F

set_option backward.isDefEq.respectTransparency false in
/-- Tensoring with a holomorphic module preserves surjectivity at each specified stalk. -/
theorem complexAnalyticTensor_surjective_stalkMap {R : Over (Spec (.of ℂ))}
    (x : complexPoints R) {F F' : SheafOfModules (complexHolomorphicRings R)} (f : F ⟶ F')
    (G : SheafOfModules (complexHolomorphicRings R))
    (hf : Function.Surjective (SheafOfModules.stalkMap (complexHolomorphicRings R) x f).hom) :
    Function.Surjective (SheafOfModules.stalkMap (complexHolomorphicRings R) x
      (((complexAnalyticTensor R).flip.obj G).map f)).hom := by
  let X := complexRingedSpace R
  let g : G ⟶ G := 𝟙 G
  let e := tensorStalkIso X x F G
  let e' := tensorStalkIso X x F' G
  have hG : Function.Surjective (stalkMapL X G.val G.val g.val x) :=
    (SheafOfModules.epi_iff_surjective_stalkMap (𝟙 G)).mp inferInstance x
  have h := tensorStalkIso_natural X x F G F' G f g
  have hm : (Functor.uncurry.obj (complexAnalyticTensor R)).map
      ((f, g) : (F, G) ⟶ (F', G)) = ((complexAnalyticTensor R).flip.obj G).map f := by
    change ((complexAnalyticTensor R).map f).app G ≫
      ((complexAnalyticTensor R).obj F').map (𝟙 G) = ((complexAnalyticTensor R).map f).app G
    exact (congrArg (((complexAnalyticTensor R).map f).app G ≫ ·)
      (((complexAnalyticTensor R).obj F').map_id G)).trans (Category.comp_id _)
  intro y
  obtain ⟨z, hz⟩ := TensorProduct.map_surjective
    (g := stalkMapL X F.val F'.val f.val x) hf hG (e' y)
  refine ⟨e.symm z, e'.injective ?_⟩
  have he : TensorProduct.map (stalkMapL X F.val F'.val f.val x)
    (stalkMapL X G.val G.val g.val x) (e (e.symm z)) =
    e' ((SheafOfModules.stalkMap (complexHolomorphicRings R) x
      (((complexAnalyticTensor R).flip.obj G).map f)).hom (e.symm z)) :=
    (DFunLike.congr_fun h (e.symm z)).trans
      (congrArg (fun k : ((complexAnalyticTensor R).obj F).obj G ⟶
        ((complexAnalyticTensor R).obj F').obj G ↦
          e' ((SheafOfModules.stalkMap (complexHolomorphicRings R) x k).hom (e.symm z))) hm)
  simpa only [e.apply_symm_apply, hz] using he.symm

set_option backward.isDefEq.respectTransparency false in
/-- The degree `d` twist of a free holomorphic module has algebraic source the corresponding
direct sum of degree `d` algebraic hyperplane twists. -/
def complexProjectiveAnalyticTwistFreeIso (n : ℕ) (d : ℤ) (r : ℕ) :
    Tw[n, d].obj (SheafOfModules.free (R := complexHolomorphicRings (P n)) (Fin r)) ≅
      (complexModuleAnalytification (P n)).obj (complexProjectiveTwistSum n d r) := by
  let A := complexModuleAnalytification (P n)
  let L := complexProjectiveAnalyticTwistLine n d
  let O := SheafOfModules.unit (complexHolomorphicRings (P n))
  let : A.IsLeftAdjoint := (complexModuleAnalytificationAdjunction (P n)).isLeftAdjoint
  let S : CategoryTheory.Sheaf (Opens.grothendieckTopology (complexPoints (P n))) CommRingCat :=
    ⟨(complexHolomorphicSheaf (P n)).presheaf, (complexHolomorphicSheaf (P n)).property⟩
  let : PreservesColimit (Discrete.functor (fun _ : Fin r ↦ O)) Tw[n, d] :=
    SheafOfModules.preservesColimitsOfSize_sheafTensor_flip_obj S L _
  exact PreservesCoproduct.iso Tw[n, d] (fun _ : Fin r ↦ O) ≪≫
    Sigma.mapIso (fun _ : Fin r ↦
      SheafOfModules.tensorSheafUnitLeftIso (complexRingedSpace (P n)) L) ≪≫
    (PreservesCoproduct.iso A (fun _ : Fin r ↦ projectiveTwist n d)).symm

/-- Pointwise generation in terms of global sections of positive twists. -/
def ProjectiveSpaceAnalyticTwistStalkGenerationStatement : Prop :=
  ∀ (n : ℕ) (F : SheafOfModules (complexHolomorphicRings (P n))), F.IsCoherent →
    ∀ x : complexPoints (P n), ∃ (m r : ℕ)
      (p : SheafOfModules.free (R := complexHolomorphicRings (P n)) (Fin r) ⟶ Tw[n, m].obj F),
      Function.Surjective (SheafOfModules.stalkMap (complexHolomorphicRings (P n)) x p).hom

set_option backward.isDefEq.respectTransparency false in
/-- Untwisting a stalkwise generating map gives a generating map from the analytification
of a finite direct sum of negative algebraic twists. -/
theorem projectiveSpaceAnalyticStalkGeneration_of_twists
    (h : ProjectiveSpaceAnalyticTwistStalkGenerationStatement) :
    ProjectiveSpaceAnalyticStalkGenerationStatement := by
  intro n F hF x
  obtain ⟨m, r, p, hp⟩ := h n F hF x
  let O := complexHolomorphicRings (P n)
  let K := SheafOfModules.stalkFunctor O x
  let i := (complexProjectiveAnalyticTwistFreeIso n (-(m : ℤ)) r).symm
  let j := complexProjectiveAnalyticTwistAddIso n m (-(m : ℤ)) F ≪≫
    eqToIso (congrArg (fun d ↦ Tw[n, d].obj F) (add_neg_cancel (m : ℤ))) ≪≫
    complexProjectiveAnalyticTwistZeroIso n F
  let q := Tw[n, -(m : ℤ)].map p
  have hq : Function.Surjective (K.map q).hom :=
    complexAnalyticTensor_surjective_stalkMap x p _ hp
  have hi : Function.Surjective (K.map i.hom).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hj : Function.Surjective (K.map j.hom).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  refine ⟨m, r, i.hom ≫ q ≫ j.hom, ?_⟩
  change Function.Surjective (K.map (i.hom ≫ q ≫ j.hom)).hom
  rw [Functor.map_comp, Functor.map_comp]
  exact (hj.comp hq).comp hi

end Langlands.Cohomology.ArtinComparison
