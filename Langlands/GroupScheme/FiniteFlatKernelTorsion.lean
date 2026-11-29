import Langlands.Algebra.FiniteFreeHopfConvolutionPower
import Langlands.GroupScheme.AffineHopfCoordinates
import Langlands.RingTheory.HopfAlgebra.CocommutativePoints
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.LocalRing.Module

/-! # Rank torsion of finite flat commutative group schemes over a local ring -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry WithConv
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme

variable {k : Type u}

section Spec

variable [CommRing k]

variable (A : Type u) [CommRing A] [HopfAlgebra k A]

/-- The identity of `Spec A` is the point given by the identity algebra map. -/
private lemma id_spec_asOver_eq_mapMulEquiv :
    𝟙 ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k))) =
      Spec.mapMulEquiv (toConv (AlgHom.id k A)) := by
  ext1
  simp [Spec.mapMulEquiv]

/-- In a finite commutative and cocommutative Hopf algebra, the identity point of its spectrum
is killed by the rank. -/
private lemma id_spec_asOver_pow_finrank [Nontrivial k] [Coalgebra.IsCocomm k A]
    [Module.Free k A] [Module.Finite k A] :
    𝟙 ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k))) ^ Module.finrank k A = 1 := by
  rw [id_spec_asOver_eq_mapMulEquiv, ← map_pow,
    FiniteFreeHopfConvolutionPower.pow_finrank_eq_one, map_one]

/-- If the points of `Spec A` with values in `A ⊗ A` commute, then `A` is cocommutative. -/
private lemma isCocomm_of_commute
    (h : ∀ (p q : (Spec (CommRingCat.of (A ⊗[k] A))).asOver (Spec (CommRingCat.of k)) ⟶
      (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k))), p * q = q * p) :
    Coalgebra.IsCocomm k A := by
  rw [← Langlands.HopfAlgebra.commute_includeLeft_includeRight_iff_isCocomm k A]
  show _ * _ = _ * _
  apply (Spec.mapMulEquiv (R := k) (S := A) (T := A ⊗[k] A)).injective
  rw [map_mul, map_mul]
  exact h _ _

end Spec

section Affine

variable [CommRing k] (K : GroupScheme (Spec (CommRingCat.of k))) [IsAffine K.X.left]

private lemma coordinateAlgebra_finite [IsFinite K.X.hom] :
    Module.Finite k (AffineCoordinates.hopfAlgebra K) := by
  let A := AffineCoordinates.hopfAlgebra K
  let e := AffineCoordinates.hopfSpecIso K
  let f := e.hom.hom.hom
  let : IsIso f := ⟨e.inv.hom.hom, congrArg (fun φ => φ.hom.hom) e.hom_inv_id,
    congrArg (fun φ => φ.hom.hom) e.inv_hom_id⟩
  let : IsIso f.left := (Over.forget _).map_isIso f
  have hfin : IsFinite (f.left ≫ K.X.hom) := inferInstance
  rw [Over.w] at hfin
  change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k A))) at hfin
  rw [IsFinite.SpecMap_iff] at hfin
  exact RingHom.finite_algebraMap.mp hfin

private lemma coordinateAlgebra_flat [Flat K.X.hom] : Module.Flat k (AffineCoordinates.hopfAlgebra K) := by
  let A := AffineCoordinates.hopfAlgebra K
  let e := AffineCoordinates.hopfSpecIso K
  let f := e.hom.hom.hom
  let : IsIso f := ⟨e.inv.hom.hom, congrArg (fun φ => φ.hom.hom) e.hom_inv_id,
    congrArg (fun φ => φ.hom.hom) e.inv_hom_id⟩
  let : IsIso f.left := (Over.forget _).map_isIso f
  have hflat : Flat (f.left ≫ K.X.hom) := inferInstance
  rw [Over.w] at hflat
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap k A))) at hflat
  rw [Flat.SpecMap_iff] at hflat
  exact RingHom.flat_algebraMap_iff.mp hflat

private theorem exists_pow_eq_one_of_coordinateAlgebra_free [Nontrivial k] [IsCommMonObj K.X]
    [IsFinite K.X.hom] [Module.Free k (AffineCoordinates.hopfAlgebra K)] :
    ∃ N : ℕ, 0 < N ∧ ∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ K.X), x ^ N = 1 := by
  let A := AffineCoordinates.hopfAlgebra K
  let e := AffineCoordinates.hopfSpecIso K
  let Y := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k))
  let f : Y ⟶ K.X := e.hom.hom.hom
  let g : K.X ⟶ Y := e.inv.hom.hom
  have : IsMonHom f := e.hom.hom.isMonHom_hom
  have hgf : g ≫ f = 𝟙 K.X := congrArg (fun φ => φ.hom.hom) e.inv_hom_id
  have hfg : f ≫ g = 𝟙 Y := congrArg (fun φ => φ.hom.hom) e.hom_inv_id
  have : IsIso f := ⟨g, hfg, hgf⟩
  have : IsIso f.left := (Over.forget _).map_isIso f
  let : Module.Finite k A := coordinateAlgebra_finite K
  have : Coalgebra.IsCocomm k A := isCocomm_of_commute A fun p q => by
    apply (cancel_mono f).1
    rw [MonObj.mul_comp, MonObj.mul_comp, mul_comm]
  have : Nontrivial A :=
    (Bialgebra.counitAlgHom k A).toRingHom.domain_nontrivial
  refine ⟨Module.finrank k A, (Module.finrank_pos_iff_of_free k A).mpr inferInstance, fun T x => ?_⟩
  have hx : x = (x ≫ g) ≫ f := by rw [Category.assoc, hgf, Category.comp_id]
  have hy : (x ≫ g) ^ Module.finrank k A = 1 := by
    rw [← Category.comp_id (x ≫ g), ← MonObj.comp_pow, id_spec_asOver_pow_finrank,
      MonObj.comp_one]
  rw [hx, ← MonObj.pow_comp, hy, MonObj.one_comp]

end Affine

/-- Points of a finite flat commutative group scheme over a local ring are
killed by the rank of its finite free coordinate algebra. -/
theorem exists_pow_eq_one_of_isFinite_of_flat [CommRing k] [IsLocalRing k]
    (K : GroupScheme (Spec (CommRingCat.of k))) [IsCommMonObj K.X] [IsFinite K.X.hom] [Flat K.X.hom] :
    ∃ N : ℕ, 0 < N ∧ ∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ K.X), x ^ N = 1 := by
  let : IsAffine K.X.left := isAffine_of_isAffineHom K.X.hom
  let : Module.Finite k (AffineCoordinates.hopfAlgebra K) := coordinateAlgebra_finite K
  let : Module.Flat k (AffineCoordinates.hopfAlgebra K) := coordinateAlgebra_flat K
  let : Module.Free k (AffineCoordinates.hopfAlgebra K) := Module.free_of_flat_of_isLocalRing
  exact exists_pow_eq_one_of_coordinateAlgebra_free K

end Langlands.GroupScheme
