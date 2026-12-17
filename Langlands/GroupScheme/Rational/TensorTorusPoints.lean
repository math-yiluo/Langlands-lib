import Langlands.GroupScheme.Torus.PointsTensorGalois
import Langlands.GroupScheme.Rational.TorusNormalizer
import Langlands.GroupScheme.SplitExistence.OppositeFactorPairs
import Langlands.GroupScheme.ConjugacyBaseChange

/-! # Points of a torus over an extension field, written as a tensor product, inside a group -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct MonoidalCategory

namespace Langlands.GroupScheme.TensorTorusPoints

open GaloisPointComparison TorusPointsTensorGalois

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- Galois conjugation of points over `K` commutes with the base change of a homomorphism. -/
theorem rationalConjugate_map {G H : GroupScheme (Spec (CommRingCat.of k))} (f : G ⟶ H)
    (σ : K ≃ₐ[k] K) (x : rationalPoints (GaloisPointComparison.baseChanged k K G)) :
    rationalConjugate k K H σ
        (rationalPoints.map ((GroupScheme.baseChange (baseMap k K)).map f) x) =
      rationalPoints.map ((GroupScheme.baseChange (baseMap k K)).map f)
        (rationalConjugate k K G σ x) := by
  apply (baseChangeCoeffEquiv k K H).injective
  rw [baseChangeCoeffEquiv_rationalConjugate, baseChangeCoeffEquiv_map, baseChangeCoeffEquiv_map,
    baseChangeCoeffEquiv_rationalConjugate]
  exact (DFunLike.congr_fun
    (affinePointsTarget_naturality G f (CommAlgCat.ofHom σ.toAlgHom)) _).symm

variable {k K} {U : CommGroupScheme (Spec (CommRingCat.of k))}
  {H : GroupScheme (Spec (CommRingCat.of k))} (i : U.toGrp ⟶ H)

variable (k K) in
/-- The point of `H` over `K` attached to an element of `Kˣ ⊗ X_*(U_K)`: evaluate the tensor
as a point of `U` over `K` and map it into `H` by `i`. -/
def torusPoint
    (a : Additive Kˣ ⊗[ULift.{u} ℤ] cocharacterLattice (TorusPointsTensorGalois.baseChanged k K U)) :
    rationalPoints (GaloisPointComparison.baseChanged k K H) :=
  rationalPoints.map ((GroupScheme.baseChange (baseMap k K)).map i)
    ((baseChangeCoeffEquiv k K U.toGrp).symm (coefficientEvaluation k K U a).toMul)

theorem torusPoint_add
    (a b : Additive Kˣ ⊗[ULift.{u} ℤ] cocharacterLattice (TorusPointsTensorGalois.baseChanged k K U)) :
    torusPoint k K i (a + b) = torusPoint k K i a * torusPoint k K i b := by
  rw [torusPoint, map_add, toMul_add, map_mul, map_mul]
  rfl

theorem torusPoint_zero : torusPoint k K i 0 = 1 := by
  rw [torusPoint, map_zero, toMul_zero, map_one, map_one]

theorem torusPoint_neg
    (a : Additive Kˣ ⊗[ULift.{u} ℤ] cocharacterLattice (TorusPointsTensorGalois.baseChanged k K U)) :
    torusPoint k K i (-a) = (torusPoint k K i a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← torusPoint_add, show -a + a = 0 from neg_add_cancel a,
    torusPoint_zero]

theorem torusPoint_sub
    (a b : Additive Kˣ ⊗[ULift.{u} ℤ] cocharacterLattice (TorusPointsTensorGalois.baseChanged k K U)) :
    torusPoint k K i (a - b) = torusPoint k K i a * (torusPoint k K i b)⁻¹ := by
  rw [sub_eq_add_neg, torusPoint_add, torusPoint_neg]

/-- On a pure tensor `x ⊗ ν`, the point is the unit `x` pushed along `ν` and then `i`. -/
theorem torusPoint_tmul (x : Additive Kˣ)
    (ν : cocharacterLattice (TorusPointsTensorGalois.baseChanged k K U)) :
    torusPoint k K i (x ⊗ₜ[ULift.{u} ℤ] ν) =
      ((unitsPointEquiv K x).toMul ≫ (CommGroupScheme.groupHom ν).hom.hom) ≫
        ((GroupScheme.baseChange (baseMap k K)).map i).hom.hom := by
  rw [torusPoint, coefficientEvaluation_tmul, toMul_ofMul, MulEquiv.symm_apply_apply]
  rfl

/-- The points of the tensor product are injective in `H` when `U` splits over `K` and the
base change of `i` is a monomorphism. -/
theorem torusPoint_injective [Mono ((GroupScheme.baseChange (baseMap k K)).map i).hom.hom.left]
    (hT : IsSplitTorus (TorusPointsTensorGalois.baseChanged k K U).toGrp) :
    Function.Injective (torusPoint k K i) := by
  intro a b h
  have h1 : (baseChangeCoeffEquiv k K U.toGrp).symm (coefficientEvaluation k K U a).toMul =
      (baseChangeCoeffEquiv k K U.toGrp).symm (coefficientEvaluation k K U b).toMul := by
    apply Over.OverMorphism.ext
    apply (cancel_mono ((GroupScheme.baseChange (baseMap k K)).map i).hom.hom.left).1
    exact congrArg (fun p => p.left) h
  have h2 := Additive.toMul.injective ((baseChangeCoeffEquiv k K U.toGrp).symm.injective h1)
  rw [← coefficientPointEquiv_apply k K U hT, ← coefficientPointEquiv_apply k K U hT] at h2
  exact (coefficientPointEquiv k K U hT).injective h2

/-- When `U` splits over `K`, every point of `H` over `K` in the image of `i` comes from the
tensor product. -/
theorem exists_torusPoint_eq (hT : IsSplitTorus (TorusPointsTensorGalois.baseChanged k K U).toGrp)
    {d : rationalPoints (GaloisPointComparison.baseChanged k K H)}
    (hd : d ∈ (SubgroupFunctor.range ((GroupScheme.baseChange (baseMap k K)).map i)).carrier
      (Over.mk (𝟙 _))) :
    ∃ a, torusPoint k K i a = d := by
  obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.1 hd
  refine ⟨(coefficientPointEquiv k K U hT).symm
    (Additive.ofMul (baseChangeCoeffEquiv k K U.toGrp t)), ?_⟩
  rw [torusPoint, ← coefficientPointEquiv_apply k K U hT, LinearEquiv.apply_symm_apply,
    toMul_ofMul, MulEquiv.symm_apply_apply]
  rfl

/-- Coefficient evaluation intertwines the diagonal Galois action on the tensor product with
Galois conjugation of points. -/
theorem coefficientEvaluation_galois (σ : K ≃ₐ[k] K)
    (a : Additive Kˣ ⊗[ULift.{u} ℤ] cocharacterLattice (TorusPointsTensorGalois.baseChanged k K U)) :
    coefficientEvaluation k K U (TensorProduct.map
        ((Langlands.ClassFieldTheory.Local.unitsRepresentation k K).ρ σ)
        ((cocharacterLattice.galoisRepresentation k K U σ).restrictScalars (ULift.{u} ℤ)) a) =
      Additive.ofMul (GaloisPoint.conjugate k K U.toGrp σ (coefficientEvaluation k K U a).toMul) := by
  induction a using TensorProduct.inductionOn with
  | tmul x ν =>
    rw [TensorProduct.map_tmul, LinearMap.restrictScalars_apply]
    exact coefficientEvaluation_galois_tmul k K U σ x ν
  | add a b ha hb =>
    rw [map_add (TensorProduct.map _ _), map_add (coefficientEvaluation k K U), ha, hb,
      map_add (coefficientEvaluation k K U), toMul_add, map_mul, ofMul_mul]

/-- Galois conjugation of points corresponds to the diagonal Galois action on the tensor
product. -/
theorem rationalConjugate_torusPoint (σ : K ≃ₐ[k] K)
    (a : Additive Kˣ ⊗[ULift.{u} ℤ] cocharacterLattice (TorusPointsTensorGalois.baseChanged k K U)) :
    rationalConjugate k K H σ (torusPoint k K i a) =
      torusPoint k K i (TensorProduct.map
        ((Langlands.ClassFieldTheory.Local.unitsRepresentation k K).ρ σ)
        ((cocharacterLattice.galoisRepresentation k K U σ).restrictScalars (ULift.{u} ℤ)) a) := by
  rw [torusPoint, torusPoint, rationalConjugate_map]
  congr 1
  apply (baseChangeCoeffEquiv k K U.toGrp).injective
  rw [baseChangeCoeffEquiv_rationalConjugate, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply, coefficientEvaluation_galois, toMul_ofMul]

/-- Points coming from the tensor product centralize the base change of `i`. -/
theorem torusPoint_mem_centralizerPoints
    (a : Additive Kˣ ⊗[ULift.{u} ℤ] cocharacterLattice (TorusPointsTensorGalois.baseChanged k K U)) :
    torusPoint k K i a ∈ centralizerPoints (T := TorusPointsTensorGalois.baseChanged k K U)
      ((GroupScheme.baseChange (baseMap k K)).map i) := by
  rw [mem_centralizerPoints, torusPoint, rationalPoints.map_apply, ← innerIso_hom_comp,
    SplitExistence.innerIso_hom_eq_id_of_comm, Category.id_comp]

/-- Conjugating a pure tensor point by a point `n` normalizing the base change of `i` through
`θ` composes its cocharacter with `θ`. -/
theorem conj_torusPoint_tmul
    {n : rationalPoints (GaloisPointComparison.baseChanged k K H)}
    {θ : TorusPointsTensorGalois.baseChanged k K U ≅ TorusPointsTensorGalois.baseChanged k K U}
    (hn : IsNormalizingPoint (T := TorusPointsTensorGalois.baseChanged k K U)
      ((GroupScheme.baseChange (baseMap k K)).map i) n θ)
    (x : Additive Kˣ) (ν : cocharacterLattice (TorusPointsTensorGalois.baseChanged k K U)) :
    n * torusPoint k K i (x ⊗ₜ[ULift.{u} ℤ] ν) * n⁻¹ =
      torusPoint k K i (x ⊗ₜ[ULift.{u} ℤ] (ν ≫ θ.hom)) := by
  have h := hn.conj_comp (Over.mk (𝟙 _)) ((unitsPointEquiv K x).toMul ≫
    (CommGroupScheme.groupHom ν).hom.hom)
  rw [constantPoint_self] at h
  rw [torusPoint_tmul, torusPoint_tmul, h, comp_groupHom_comp]

/-- Conjugating the Galois conjugate of a tensor point by a point `n` normalizing the base change
of `i` through `θ` gives the tensor point transformed by `σ` on units and by `φ` on cocharacters,
when `φ ν` is the Galois conjugate of `ν` followed by `θ`. -/
theorem conj_rationalConjugate_torusPoint
    {n : rationalPoints (GaloisPointComparison.baseChanged k K H)}
    {θ : TorusPointsTensorGalois.baseChanged k K U ≅ TorusPointsTensorGalois.baseChanged k K U}
    (hn : IsNormalizingPoint (T := TorusPointsTensorGalois.baseChanged k K U)
      ((GroupScheme.baseChange (baseMap k K)).map i) n θ)
    (σ : K ≃ₐ[k] K)
    (φ : cocharacterLattice (TorusPointsTensorGalois.baseChanged k K U) →ₗ[ULift.{u} ℤ]
      cocharacterLattice (TorusPointsTensorGalois.baseChanged k K U))
    (hφ : ∀ ν, cocharacterLattice.galoisRepresentation k K U σ ν ≫ θ.hom = φ ν)
    (a : Additive Kˣ ⊗[ULift.{u} ℤ] cocharacterLattice (TorusPointsTensorGalois.baseChanged k K U)) :
    n * rationalConjugate k K H σ (torusPoint k K i a) * n⁻¹ =
      torusPoint k K i (TensorProduct.map
        ((Langlands.ClassFieldTheory.Local.unitsRepresentation k K).ρ σ) φ a) := by
  induction a using TensorProduct.inductionOn with
  | tmul x ν =>
    rw [rationalConjugate_torusPoint, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.restrictScalars_apply, conj_torusPoint_tmul i hn, hφ]
  | add a b ha hb =>
    rw [torusPoint_add, map_mul, map_add, torusPoint_add, ← ha, ← hb]
    simp only [mul_assoc, inv_mul_cancel_left]

end Langlands.GroupScheme.TensorTorusPoints
