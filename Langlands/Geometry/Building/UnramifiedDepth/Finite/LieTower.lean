import Langlands.Geometry.Building.TameDescent.UpperGroupComparison
import Langlands.GroupScheme.IntegralModel.LieLatticeCoefficientExtension
import Langlands.GroupScheme.Reductive.PinningScalarCoherence

/-! # Coefficient towers for generic Lie algebras -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.GroupScheme

open GaloisPointComparison

section Tower

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k l K : Type u} [Field k] [Field l] [Field K]
  [Algebra k l] [Algebra l K] [Algebra k K] [IsScalarTower k l K]
  (G : GroupScheme (Spec (CommRingCat.of k)))

variable (f : baseChanged l K (baseChanged k l G) ⟶ baseChanged k K G)

private theorem kernelFieldExtension_tower_projection
    (hf : f.hom.hom.left ≫ pullback.fst G.X.hom (baseMap k K) =
      pullback.fst (baseChanged k l G).X.hom (baseMap l K) ≫
        pullback.fst G.X.hom (baseMap k l))
    (x : lieKernel G k) :
    (Lie.targetMap f K
      (Lie.kernelFieldExtension (K := K) (baseChanged k l G)
        (Lie.kernelFieldExtension (K := l) G x))).val.left ≫
      pullback.fst G.X.hom (baseMap k K) =
    (Lie.kernelFieldExtension (K := K) G x).val.left ≫
      pullback.fst G.X.hom (baseMap k K) := by
  simp only [lieKernelTarget_val, Over.comp_left, Category.assoc, hf]
  rw [← Category.assoc,
    Lie.kernelFieldExtension_val_fst_eq (K := K) (baseChanged k l G),
    Category.assoc, Lie.kernelFieldExtension_val_fst_eq (K := l) G,
    Lie.kernelFieldExtension_val_fst_eq (K := K) G,
    ← Category.assoc, Lie.dualNumberSpecMap_tower]

private theorem kernelFieldExtension_tower_of_fst
    (hf : f.hom.hom.left ≫ pullback.fst G.X.hom (baseMap k K) =
      pullback.fst (baseChanged k l G).X.hom (baseMap l K) ≫
        pullback.fst G.X.hom (baseMap k l))
    (x : lieKernel G k) :
    Lie.targetMap f K
      (Lie.kernelFieldExtension (K := K) (baseChanged k l G)
        (Lie.kernelFieldExtension (K := l) G x)) =
      Lie.kernelFieldExtension (K := K) G x := by
  apply (Lie.kernelBaseChangeEquiv k K G K).injective
  apply Subtype.ext
  apply Over.OverMorphism.ext
  simpa only [Lie.kernelBaseChangeEquiv_val, Lie.affineBaseChangeEquiv_left] using
    kernelFieldExtension_tower_projection G f hf x

end Tower

namespace GenericLie

private theorem equiv_baseChangeMap_toMul {k K : Type u} [Field k] [Field K] [Algebra k K]
    (R A : Type u) [CommRing R] [CommRing A] [Algebra R k] [Algebra A K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (X : GenericLie R G) :
    (equiv A (baseChanged k K G) (baseChangeMap R A K G X)).toMul =
      Lie.kernelFieldExtension (K := K) G (equiv R G X).toMul := by
  rw [baseChangeMap_apply, LinearEquiv.apply_symm_apply]
  rfl

private theorem equiv_map_toMul {K : Type u} [Field K] (A : Type u)
    [CommRing A] [Algebra A K] {G H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] (f : G ⟶ H) (X : GenericLie A G) :
    (equiv A H (map A f X)).toMul = Lie.targetMap f K (equiv A G X).toMul := by
  rw [map_apply, LinearEquiv.apply_symm_apply, Lie.targetMapLinear_apply]
  rfl

section Tower

variable {k l K : Type u} [Field k] [Field l] [Field K]
  [Algebra k l] [Algebra l K] [Algebra k K] [IsScalarTower k l K]
  (G : GroupScheme (Spec (CommRingCat.of k)))
  (R S A : Type u) [CommRing R] [CommRing S] [CommRing A]
  [Algebra R k] [Algebra S l] [Algebra A K] [IsAffineHom G.X.hom]

private theorem baseChangeMap_tower_of_fst
    (f : baseChanged l K (baseChanged k l G) ⟶ baseChanged k K G)
    (hf : f.hom.hom.left ≫ pullback.fst G.X.hom (baseMap k K) =
      pullback.fst (baseChanged k l G).X.hom (baseMap l K) ≫
        pullback.fst G.X.hom (baseMap k l))
    (X : GenericLie R G) :
    map A f (baseChangeMap S A K (baseChanged k l G) (baseChangeMap R S l G X)) =
      baseChangeMap R A K G X := by
  apply (equiv A (baseChanged k K G)).injective
  apply Additive.toMul.injective
  rw [equiv_map_toMul, equiv_baseChangeMap_toMul, equiv_baseChangeMap_toMul,
    equiv_baseChangeMap_toMul]
  exact kernelFieldExtension_tower_of_fst G f hf (equiv R G X).toMul

/-- Iterated coefficient extension of generic Lie elements agrees with direct extension
through the canonical pullback comparison. -/
theorem baseChangeMap_tower (X : GenericLie R G) :
    map A (towerBaseChangeIso k l K G).hom
        (baseChangeMap S A K (baseChanged k l G) (baseChangeMap R S l G X)) =
      baseChangeMap R A K G X :=
  baseChangeMap_tower_of_fst G R S A _ (towerBaseChangeIso_hom_fst k l K G) X

end Tower

section Naturality

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  (R A : Type u) [CommRing R] [CommRing A] [Algebra R k] [Algebra A K]
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- Coefficient extension of a generic Lie element is natural in the group. -/
theorem baseChangeMap_target (f : G ⟶ H) (X : GenericLie R G) :
    baseChangeMap R A K H (map R f X) =
      map A ((GroupScheme.baseChange (baseMap k K)).map f)
        (baseChangeMap R A K G X) := by
  simp only [baseChangeMap_apply, map_apply, LinearEquiv.apply_symm_apply]
  exact congrArg (equiv A (baseChanged k K H)).symm
    (congrArg Additive.ofMul (Lie.kernelFieldExtension_target f (equiv R G X).toMul))

end Naturality

end GenericLie

end Langlands.GroupScheme

