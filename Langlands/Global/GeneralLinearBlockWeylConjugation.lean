import Langlands.Global.AdelicBlockEisensteinGeometry
import Langlands.Global.AdelicIntertwiningOperator
import Langlands.GroupScheme.GeneralLinearPermutationConjugation
import Langlands.Representation.CuspidalSupport.BlockPermutation

/-! # Weyl conjugation of the scheme block Levis of `GL_N` -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.GroupScheme.GeneralLinear

variable {N : ℕ} (R : CommRingCat.{u}) {a b : Fin N → ℤ} {τ : Equiv.Perm (Fin N)}

/-- Inverse image of a block Levi under a permutation point. Equality of the weights
on each block determines the Levi. -/
theorem blockLevi_eq_comap_innerIso_permPoint
    (h : ∀ i j, a (τ i) = a (τ j) ↔ b i = b j) :
    blockLevi (Fin N) R a =
      (blockLevi (Fin N) R b).comap ((groupScheme (Fin N) R).innerIso (permPoint R τ.symm)).hom := by
  ext T x
  rw [SubgroupFunctor.mem_comap, comp_innerIso_hom]
  change pointsEquiv (Fin N) R T x ∈ blockLeviSubgroup _ a ↔
    pointsEquiv (Fin N) R T _ ∈ blockLeviSubgroup _ b
  rw [map_mul, map_mul, map_inv, pointsEquiv_constantPoint_permPoint]
  simp only [mem_blockLeviSubgroup, permGL_symm_conj_apply]
  constructor
  · intro hx i j hij
    exact hx _ _ (fun he => hij ((h i j).mp he))
  · intro hx i j hij
    obtain ⟨i', rfl⟩ := τ.surjective i
    obtain ⟨j', rfl⟩ := τ.surjective j
    exact hx _ _ (fun he => hij ((h i' j').mpr he))

private theorem isRepresentedBy_blockLevi_comp_permPoint_inv
    (h : ∀ i j, a (τ i) = a (τ j) ↔ b i = b j) :
    (blockLevi (Fin N) R a).IsRepresentedBy
      (blockLeviHom (Fin N) R b ≫ ((groupScheme (Fin N) R).innerIso (permPoint R τ.symm)).inv) := by
  rw [blockLevi_eq_comap_innerIso_permPoint R h]
  exact (isRepresentedBy_blockLevi (Fin N) R b).comp_iso
    ((groupScheme (Fin N) R).innerIso (permPoint R τ.symm)).symm

/-- The inverse permutation isomorphism from the target block Levi to the source block Levi. -/
def blockLeviIsoOfPermutation (h : ∀ i j, a (τ i) = a (τ j) ↔ b i = b j) :
    blockLeviScheme (Fin N) R b ≅ blockLeviScheme (Fin N) R a :=
  (isRepresentedBy_blockLevi_comp_permPoint_inv R h).isoOfIsRepresentedBy
    (isRepresentedBy_blockLevi (Fin N) R a)

theorem blockLeviIsoOfPermutation_hom_comp (h : ∀ i j, a (τ i) = a (τ j) ↔ b i = b j) :
    (blockLeviIsoOfPermutation R h).hom ≫ blockLeviHom (Fin N) R a =
      blockLeviHom (Fin N) R b ≫ ((groupScheme (Fin N) R).innerIso (permPoint R τ.symm)).inv :=
  (isRepresentedBy_blockLevi_comp_permPoint_inv R h).isoOfIsRepresentedBy_hom_comp _

end Langlands.GroupScheme.GeneralLinear

namespace Langlands.Global.AdelicBlockEisensteinGeometry

open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.GeneralLinear (BlockShape)

variable (F : Type u) [Field F] {N : ℕ} (B C : BlockShape N) {τ : Equiv.Perm (Fin N)}

/-- A permutation preserving the block partitions gives a rational Weyl conjugation
between the corresponding scheme parabolics. -/
theorem isWeylConjugation_of_blockPermutation
    (h : ∀ i j, blockShapeWeight B (τ i) = blockShapeWeight B (τ j) ↔
      blockShapeWeight C i = blockShapeWeight C j) :
    IsWeylConjugation (blockParabolicHom (Fin N) (CommRingCat.of F) (blockShapeWeight B))
      (blockLeviInclusion F B)
      (blockParabolicHom (Fin N) (CommRingCat.of F) (blockShapeWeight C))
      (blockLeviInclusion F C) (permPoint (CommRingCat.of F) τ.symm)
      (blockLeviIsoOfPermutation (CommRingCat.of F) h).hom := by
  refine ⟨inferInstance, ?_⟩
  rw [blockLeviInclusion_comp, ← Category.assoc, blockLeviInclusion_comp]
  exact blockLeviIsoOfPermutation_hom_comp (CommRingCat.of F) h

variable (σ : Equiv.Perm (Fin B.length))

/-- The coordinate permutation attached to a permutation of the blocks carries the
source block partition to the target block partition. -/
theorem blockShapeWeight_eq_iff_of_permutedIndices (x y : Fin N) :
    blockShapeWeight B ((B.blockPermutation σ).symm x) =
        blockShapeWeight B ((B.blockPermutation σ).symm y) ↔
      blockShapeWeight (B.permute σ) x = blockShapeWeight (B.permute σ) y := by
  obtain ⟨i, a, rfl⟩ := exists_eq_index (B.permute σ) x
  obtain ⟨j, b, rfl⟩ := exists_eq_index (B.permute σ) y
  change Fin B.length at i j
  have hindex (p : Fin B.length) (c : Fin ((B.permute σ).size p)) :
      (B.blockPermutation σ).symm ((B.permute σ).index p c) = B.index (σ p) c := by
    rw [Equiv.symm_apply_eq]
    exact (B.blockPermutation_index σ p c).symm
  rw [hindex i a, hindex j b, blockShapeWeight_eq_iff, blockShapeWeight_eq_iff, σ.injective.eq_iff]

/-- The rational point of a block permutation, with the corresponding Levi isomorphism,
is a Weyl conjugation. -/
theorem isWeylConjugation_blockPermutation :
    IsWeylConjugation (blockParabolicHom (Fin N) (CommRingCat.of F) (blockShapeWeight B))
      (blockLeviInclusion F B)
      (blockParabolicHom (Fin N) (CommRingCat.of F) (blockShapeWeight (B.permute σ)))
      (blockLeviInclusion F (B.permute σ)) (permPoint (CommRingCat.of F) (B.blockPermutation σ))
      (blockLeviIsoOfPermutation (CommRingCat.of F) (blockShapeWeight_eq_iff_of_permutedIndices B σ)).hom :=
  isWeylConjugation_of_blockPermutation F B (B.permute σ) (blockShapeWeight_eq_iff_of_permutedIndices B σ)

end Langlands.Global.AdelicBlockEisensteinGeometry
