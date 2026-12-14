import Langlands.BaseChange.Unitary.IntegralBlockProductPoints
import Langlands.GroupScheme.AffineWeilRestrictionTopology
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints

/-! # Point tests under Weil restriction for integral block orbits -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u

namespace Langlands.GroupScheme

open Langlands.AlgebraicGeometry.PointTopology

variable (A B k : Type u) [CommRing A] [CommRing B] [CommRing k] [Algebra A B] [Algebra A k]


theorem extendsToSection_iff (G : GroupScheme (Spec (CommRingCat.of A))) (x : G.affinePoints (CommAlgCat.of (CommRingCat.of A) k)) :
    ExtendsToSection (G := G) x ↔
    ∃ y : G.affinePoints (CommAlgCat.of (CommRingCat.of A) A),
      G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId A k)) y = x := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨rationalPointEquiv A G.X y, Over.OverMorphism.ext ?_⟩
    change Spec.algebraMap A k ≫ (rationalPointEquiv A G.X y).left = x.left
    rw [rationalPointEquiv_left]
    exact hy
  · rintro ⟨y,rfl⟩
    refine ⟨(rationalPointEquiv A G.X).symm y, ?_⟩
    erw [rationalPointEquiv_symm_left]
    rfl

namespace AffineWeil

variable [Module.Finite A B] [Module.Projective A B]
  {G H T : GroupScheme (Spec (CommRingCat.of B))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
  [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom]


theorem points_mem_range (p : H ⟶ G) (x : (groupScheme A B G).affinePoints (CommAlgCat.of (CommRingCat.of A) k)) :
    x ∈ (SubgroupFunctor.range (map A B p)).carrier ((algSpec (CommRingCat.of A)).obj (Opposite.op (CommAlgCat.of (CommRingCat.of A) k))) ↔
      pointsEquiv A B G k x ∈ (SubgroupFunctor.range p).carrier ((algSpec (CommRingCat.of B)).obj (Opposite.op (CommAlgCat.of (CommRingCat.of B) (B ⊗[A] k)))) := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨pointsEquiv A B H k y, (map_affinePoints A B p k y).symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := (pointsEquiv A B H k).surjective y
    exact ⟨z, (pointsEquiv A B G k).injective ((map_affinePoints A B p k z).trans hy)⟩

theorem points_mem_kernel_comp (p : H ⟶ G) (δ : H ⟶ T) (x : (groupScheme A B G).affinePoints (CommAlgCat.of (CommRingCat.of A) k)) :
    x ∈ (SubgroupFunctor.range (kernelι (map A B δ) ≫ map A B p)).carrier ((algSpec (CommRingCat.of A)).obj (Opposite.op (CommAlgCat.of (CommRingCat.of A) k))) ↔
      pointsEquiv A B G k x ∈ (SubgroupFunctor.range (kernelι δ ≫ p)).carrier ((algSpec (CommRingCat.of B)).obj (Opposite.op (CommAlgCat.of (CommRingCat.of B) (B ⊗[A] k)))) := by
  rw [mem_range_kernel_comp, mem_range_kernel_comp]
  constructor
  · rintro ⟨y,rfl,hy⟩
    refine ⟨pointsEquiv A B H k y, (map_affinePoints A B p k y).symm, ?_⟩
    exact (map_affinePoints A B δ k y).symm.trans
      ((congrArg (pointsEquiv A B T k) hy).trans (map_one _))
  · rintro ⟨y,hy,hz⟩
    obtain ⟨z,rfl⟩ := (pointsEquiv A B H k).surjective y
    exact ⟨z, (pointsEquiv A B G k).injective ((map_affinePoints A B p k z).trans hy),
      (pointsEquiv A B T k).injective ((map_affinePoints A B δ k z).trans (hz.trans (map_one _).symm))⟩

omit [Module.Finite A B] [Module.Projective A B] in
private theorem unit_tensor_map :
    Algebra.TensorProduct.lTensor (S := B) B (Algebra.ofId A k) =
      (Algebra.ofId B (B ⊗[A] k)).comp (Algebra.TensorProduct.rid A B B).toAlgHom := by
  ext

theorem points_extends (x : (groupScheme A B G).affinePoints (CommAlgCat.of (CommRingCat.of A) k)) :
    ExtendsToSection (G := groupScheme A B G) x ↔
      ExtendsToSection (G := G) (pointsEquiv A B G k x) := by
  rw [extendsToSection_iff A k, extendsToSection_iff B (B ⊗[A] k)]
  have he (y : (groupScheme A B G).affinePoints (CommAlgCat.of (CommRingCat.of A) A)) :
      pointsEquiv A B G k ((groupScheme A B G).affinePointMap (CommAlgCat.ofHom (Algebra.ofId A k)) y) =
        G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId B (B ⊗[A] k))) (basePointsEquiv A B G y) := by
    rw [pointsEquiv_naturality, unit_tensor_map]
    exact DFunLike.congr_fun (G.affinePointMap_comp
      (CommAlgCat.ofHom (Algebra.TensorProduct.rid A B B).toAlgHom)
      (CommAlgCat.ofHom (Algebra.ofId B (B ⊗[A] k)))) _
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨basePointsEquiv A B G y, (he y).symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := (basePointsEquiv A B G).surjective y
    exact ⟨z,(pointsEquiv A B G k).injective ((he z).trans hy)⟩

end AffineWeil
end Langlands.GroupScheme

namespace Langlands.BaseChange.Unitary.IntegralBlockOrbit

open AdjointPattern GroupScheme

variable {A : Type u} [CommRing A] {n : ℕ} (D : IntegralBlockOrbit A n)
  (k : Type u) [CommRing k] [Algebra A k]

abbrev blockGroup := (blocks D.shape D.reverse).group D.c D.involutive D.basis
abbrev upperGroup := (upper D.shape D.reverse).group D.c D.involutive D.basis

abbrev upperHom : D.upperGroup ⟶ D.blockGroup :=
  inclusionHom D.c D.involutive D.basis (upper_le_blocks D.shape D.reverse)

abbrev diagHom := inclusionHom D.c D.involutive D.basis (diagonal_le (upper D.shape D.reverse))

abbrev scalarTest := CommAlgCat.of (CommRingCat.of D.R) (D.R ⊗[A] k)

/-- Read the points of the restricted group in the original group over the tensor product. -/
def points : (Over.mk (Spec.algebraMap A k) ⟶ D.ambient.X) ≃*
    D.blockGroup.affinePoints (D.scalarTest k) :=
  AffineWeil.pointsEquiv A D.R D.blockGroup k

variable (x : Over.mk (Spec.algebraMap A k) ⟶ D.ambient.X)

theorem extends_iff : ExtendsToSection (G := D.ambient) x ↔
    ExtendsToSection (G := D.blockGroup) (D.points k x) :=
  AffineWeil.points_extends A D.R k (G := D.blockGroup) x

theorem triangular_iff : x ∈ (SubgroupFunctor.range D.embed).carrier _ ↔
    D.points k x ∈ (SubgroupFunctor.range D.upperHom).carrier _ :=
  AffineWeil.points_mem_range A D.R k D.upperHom x

set_option maxHeartbeats 600000 in
theorem diagonal_iff : x ∈ (SubgroupFunctor.range (D.incl ≫ D.embed)).carrier _ ↔
    D.points k x ∈ (SubgroupFunctor.range (D.diagHom ≫ D.upperHom)).carrier _ := by
  have h := AffineWeil.points_mem_range A D.R k (D.diagHom ≫ D.upperHom) x
  rw [AffineWeil.map_comp] at h
  exact h

theorem unitriangular_iff : x ∈ (SubgroupFunctor.range (kernelι D.proj ≫ D.embed)).carrier _ ↔
    D.points k x ∈ (SubgroupFunctor.range
      (unitriangularHom D.shape D.reverse D.c D.involutive D.basis ≫ D.upperHom)).carrier _ :=
  AffineWeil.points_mem_kernel_comp A D.R k D.upperHom
    (diagonalHom D.shape D.reverse D.c D.involutive D.basis) x

end Langlands.BaseChange.Unitary.IntegralBlockOrbit
