import Langlands.Correspondence.Laumon.AffineFunctionZero
import WeilConjectures.Mathlib.AlgebraicGeometry.AffineSpace

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace Langlands.Henniart.Laumon

private abbrev LineIndex : Type u := ULift.{u} (Fin 1)

local notation "n" => LineIndex

/-- The polynomial spectrum is the affine line with its unique affine-space coordinate. -/
def polynomialSpecIsoAffineLine (R : Type u) [CommRing R] :
    Spec (.of R[X]) ≅ 𝔸(n; Spec (.of R)) :=
  Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv R n).toRingEquiv.toCommRingCatIso.op ≪≫
    (AffineSpace.SpecIso n (.of R)).symm

private lemma polynomialSpecIsoAffineLine_hom (R : Type u) [CommRing R] :
    (polynomialSpecIsoAffineLine R).hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv R n).toRingEquiv.toRingHom) ≫
        (AffineSpace.SpecIso n (.of R)).inv := rfl

@[reassoc]
theorem polynomialSpecIsoAffineLine_over (R : Type u) [CommRing R] :
    (polynomialSpecIsoAffineLine R).hom ≫ 𝔸(n; Spec (.of R)) ↘ Spec (.of R) =
      Spec.map (CommRingCat.ofHom (C : R →+* R[X])) := by
  rw [polynomialSpecIsoAffineLine_hom, Category.assoc, AffineSpace.SpecIso_inv_over,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext r
  simp

theorem polynomialSpecIsoAffineLine_appTop_coord (R : Type u) [CommRing R] (i : n) :
    (polynomialSpecIsoAffineLine R).hom.appTop (AffineSpace.coord (Spec (.of R)) i) =
      (Scheme.ΓSpecIso (.of R[X])).inv X := by
  rw [polynomialSpecIsoAffineLine_hom, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  simp

variable {k R : Type u} [CommRing k] [CommRing R]

/-- The map defined by evaluating a polynomial at a function is the affine-space map
whose coordinate is that function. -/
theorem affineFunctionMorphism_comp_polynomialSpecIso (α : k →+* R) (f : R) :
    affineFunctionMorphism α f ≫ (polynomialSpecIsoAffineLine k).hom =
      AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom α))
        (fun _ : n ↦ (Scheme.ΓSpecIso (.of R)).inv f) := by
  refine AffineSpace.hom_ext ?_ fun i ↦ ?_
  · rw [Category.assoc, polynomialSpecIsoAffineLine_over, AffineSpace.homOfVector_over,
      affineFunctionMorphism, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext r
    change (C r).eval₂ α f = α r
    exact Polynomial.eval₂_C α f
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      polynomialSpecIsoAffineLine_appTop_coord, AffineSpace.homOfVector_appTop_coord,
      affineFunctionMorphism, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
      CommRingCat.comp_apply]
    simp

/-- The origin given by evaluation at zero corresponds to the zero section of the affine line. -/
theorem polynomialSpecIsoAffineLine_origin (k : Type u) [CommRing k] :
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k))) ≫
        (polynomialSpecIsoAffineLine k).hom = AffineSpace.zeroSection n (Spec (.of k)) := by
  refine AffineSpace.hom_ext ?_ fun i ↦ ?_
  · rw [Category.assoc, polynomialSpecIsoAffineLine_over, AffineSpace.zeroSection_over,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id, ← CommRingCat.ofHom_id]
    congr 2
    ext r
    simp
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      polynomialSpecIsoAffineLine_appTop_coord, AffineSpace.zeroSection_appTop_coord,
      ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    simp

end Langlands.Henniart.Laumon
