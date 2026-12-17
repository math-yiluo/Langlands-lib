import Langlands.Ngo.Nonstandard.TorusHaar

/-! # Paired Haar measures under changes of character coordinates -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

universe u

private theorem representsMultiple_coordinates {A B : BasedDatum} (ψ : Isogeny A B)
    {F : Type u} [Field F] {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (e e' : A.X ≃ₗ[ℤ] geometricCharacters T) (d d' : B.X ≃ₗ[ℤ] geometricCharacters U)
    (h : CompatibleSquare ψ ψ (e.trans e'.symm).toLinearMap (d.trans d'.symm).toLinearMap)
    (n : ℕ) (f : T ⟶ U) :
    RepresentsMultiple e d ψ.pull n f ↔ RepresentsMultiple e' d' ψ.pull n f := by
  let a := e.trans e'.symm
  let b := d.trans d'.symm
  let P := characterLattice.pullback
    ((CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map f)
  have eq (y : B.X) :
      ratMap A.X (e.symm (P (d y))) = n • ψ.pull (ratMap B.X y) ↔
      ratMap A.X (e'.symm (P (d' (b y)))) = n • ψ.pull (ratMap B.X (b y)) := by
    rw [← (a.baseChange ℤ ℚ _ _).injective.eq_iff, map_nsmul]
    change ratMap A.X (a (e.symm (P (d y)))) =
      n • a.toLinearMap.baseChange ℚ (ψ.pull (ratMap B.X y)) ↔ _
    rw [h]
    simp only [a, b, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  constructor
  · intro hf z
    obtain ⟨y, rfl⟩ := b.surjective z
    exact (eq y).mp (hf y)
  · exact fun hf y => (eq y).mpr (hf (b y))

/-- The same morphism and multiplier witness the relation in either coordinate system. -/
theorem pairedHaarCoordinates {A B : BasedDatum} (ψ : Isogeny A B) {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left] [IsAffine U.X.left]
    (e e' : A.X ≃ₗ[ℤ] geometricCharacters T) (d d' : B.X ≃ₗ[ℤ] geometricCharacters U) :
    PairedHaarCoordinatesStatement ψ e e' d d' := by
  intro h mu nu
  constructor
  · rintro ⟨n, f, hn, hf, hm⟩
    exact ⟨n, f, hn, (representsMultiple_coordinates ψ e e' d d' h n f).mp hf, hm⟩
  · rintro ⟨n, f, hn, hf, hm⟩
    exact ⟨n, f, hn, (representsMultiple_coordinates ψ e e' d d' h n f).mpr hf, hm⟩

end Langlands.Ngo.Nonstandard
