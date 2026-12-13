import Langlands.Geometry.FormalGroup.DieudonneCovectorReconstructionCotangent

/-! # Homomorphisms from affine point reconstruction -/

noncomputable section

universe u

namespace Langlands.DieudonneCovectors

open _root_.AlgebraicGeometry CategoryTheory Opposite WittCovector
open GroupScheme.AffineCoordinates GroupScheme.AffineHopfMorphism
open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
attribute [local instance] coordinateCharP

variable (T U : FinitePGroupScheme p k)
local notation "A" => hopfAlgebra (CommGroupScheme.toGrp (FinitePGroupScheme.G T))
local notation "B" => hopfAlgebra (CommGroupScheme.toGrp (FinitePGroupScheme.G U))
local notation "M" => ofGroupScheme p k (FinitePGroupScheme.G T)
local notation "N" => ofGroupScheme p k (FinitePGroupScheme.G U)
local notation "D" => finiteModule p k
local notation "W" => WittVector p k

/-- The uniqueness part of reconstruction separates affine points. -/
theorem pointEvaluation_ext (h : HasAffinePointReconstruction p k U)
    {R : Type u} [CommRing R] [Algebra k R] [CharP R p] {a b : B →ₐ[k] R}
    (he : ∀ x : N, Full.map a x.val = Full.map b x.val) : a = b :=
  (h R (pointEvaluation p k U b) (pointEvaluation_frobenius p k U b)
    (pointEvaluation_verschiebung p k U b)).unique he (fun _ => rfl)

private theorem comul_of_primitive_image (h : HasAffinePointReconstruction p k U)
    (a : B →ₐ[k] A) (ha : ∀ x : N, Full.map a x.val ∈ M) :
    (Algebra.TensorProduct.map a a).comp (Bialgebra.comulAlgHom k B) =
      (Bialgebra.comulAlgHom k A).comp a := by
  let : CharP (A ⊗[k] A) p := bialgebraCharP p k _
  let : CharP (B ⊗[k] B) p := bialgebraCharP p k _
  apply pointEvaluation_ext p k U h
  intro x
  rw [Full.map_comp, Full.map_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    (mem_primitives_iff p k B).mp x.property, (mem_primitives_iff p k A).mp (ha x),
    map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply (Full.map (Algebra.TensorProduct.map a a)),
    ← Full.map_comp, ← Full.map_comp, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight, Full.map_comp, Full.map_comp]
  rfl

private theorem counit_of_primitive_image (h : HasAffinePointReconstruction p k U)
    (a : B →ₐ[k] A) (ha : ∀ x : N, Full.map a x.val ∈ M) :
    (Bialgebra.counitAlgHom k A).comp a = Bialgebra.counitAlgHom k B := by
  apply pointEvaluation_ext p k U h
  intro x
  apply Full.ext
  intro i
  rw [Full.map_coeff, Full.map_coeff, AlgHom.comp_apply, ← Full.map_coeff,
    counit_coeff_eq_zero p k x i]
  exact counit_coeff_eq_zero p k (⟨_, ha x⟩ : M) i

private def hopfEquiv : (T.G ⟶ U.G) ≃ (B →ₐc[k] A) :=
  (show (T.G ⟶ U.G) ≃ (T.G.toGrp ⟶ U.G.toGrp) from
    ⟨Additive.toMul, Additive.ofMul, fun _ => rfl, fun _ => rfl⟩).trans <|
  ((hopfSpecIso T.G.toGrp).symm.homCongr (hopfSpecIso U.G.toGrp).symm).trans <|
  (hopfSpec.fullyFaithful.homEquiv).symm.trans <| (opEquiv _ _).trans
    { toFun := fun f => f.hom
      invFun := CommHopfAlgCat.ofHom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [Fact p.Prime] [CharP k p] [PerfectRing k p] in
private theorem hopfEquiv_apply (f : T.G ⟶ U.G) :
    hopfEquiv p k T U f = (pullback (CommGroupScheme.groupHom f)).hom := rfl

/-- Pullback as an additive map into the group of intertwiners. -/
def finitePullback : (T.G ⟶ U.G) →+ (D U).Hom (D T) :=
  (pullbackHom p k).codRestrict ((D U).homGroup (D T)) (fun f =>
    ⟨pullbackCovector_frobenius p k f, pullbackCovector_verschiebung p k f⟩)

theorem finitePullback_injective (h : HasAffinePointReconstruction p k U) :
    Function.Injective (finitePullback p k T U) := by
  intro f g he
  apply (hopfEquiv p k T U).injective
  rw [hopfEquiv_apply, hopfEquiv_apply]
  apply BialgHom.coe_toAlgHom_injective
  apply pointEvaluation_ext p k U h
  intro x
  exact congrArg (fun z : (D U).Hom (D T) => (show M from z.val x).val) he

theorem finitePullback_surjective (h : HasAffinePointReconstruction p k U) :
    Function.Surjective (finitePullback p k T U) := by
  intro g
  let f : N →ₗ[W] Full p A := (M).subtype.comp g.val
  obtain ⟨a, ha, _⟩ := h A f (fun x => congrArg (fun z : M => z.val) (g.property.1 x))
    (fun x => congrArg (fun z : M => z.val) (g.property.2 x))
  have hm (x : N) : Full.map a x.val ∈ M := by
    rw [ha x]
    exact (show M from g.val x).property
  let b := BialgHom.ofAlgHom a (counit_of_primitive_image p k T U h a hm)
    (comul_of_primitive_image p k T U h a hm)
  obtain ⟨i, hi⟩ := (hopfEquiv p k T U).surjective b
  refine ⟨i, Subtype.ext ?_⟩
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change Full.map (hopfEquiv p k T U i).toAlgHom (show N from x).val = f x
  rw [hi]
  exact ha x

/-- Full faithfulness for maps into a group satisfying affine reconstruction. -/
def finiteHomEquiv (h : HasAffinePointReconstruction p k U) :
    (T.G ⟶ U.G) ≃+ (D U).Hom (D T) :=
  AddEquiv.ofBijective (finitePullback p k T U)
    ⟨finitePullback_injective p k T U h, finitePullback_surjective p k T U h⟩

theorem finiteHomEquiv_apply (h : HasAffinePointReconstruction p k U) (f : T.G ⟶ U.G) :
    (finiteHomEquiv p k T U h f).val = pullbackCovector p k f := rfl

theorem finiteHomEquiv_id (h : HasAffinePointReconstruction p k T) :
    (finiteHomEquiv p k T T h (𝟙 T.G)).val = LinearMap.id :=
  pullbackCovector_id p k

theorem finiteHomEquiv_comp (Z : FinitePGroupScheme p k)
    (hU : HasAffinePointReconstruction p k U) (hZ : HasAffinePointReconstruction p k Z)
    (f : T.G ⟶ U.G) (g : U.G ⟶ Z.G) :
    (finiteHomEquiv p k T Z hZ (f ≫ g)).val =
      (finiteHomEquiv p k T U hU f).val.comp (finiteHomEquiv p k U Z hZ g).val :=
  pullbackCovector_comp p k f g

end Langlands.DieudonneCovectors
