import Langlands.AlgebraicGeometry.NormalCrossingsComplement
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! # Density of strict normal crossings complements -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

private theorem affineSpace_coord_ne_zero {n : ℕ} (i : Fin n) :
    AffineSpace.coord (Spec (.of ℂ)) i ≠ 0 := by
  intro h
  have h' := congrArg (AffineSpace.SpecIso (Fin n) (CommRingCat.of ℂ)).inv.appTop h
  rw [AffineSpace.SpecIso_inv_appTop_coord, map_zero] at h'
  let e := Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))
  apply MvPolynomial.X_ne_zero (R := ℂ) i
  apply e.symm.commRingCatIsoToRingEquiv.injective
  change e.inv (.X i) = e.inv 0
  simpa only [map_zero] using h'

/-- The image of a strict normal crossings complement is dense in the ambient scheme. -/
theorem IsStrictNormalCrossingsComplement.dense_range {X R : Over (Spec (.of ℂ))}
    {j : X ⟶ R} (h : IsStrictNormalCrossingsComplement j) : Dense (Set.range j.left) := by
  obtain ⟨_, charts⟩ := h
  change Dense (j.left.opensRange : Set R.left)
  intro r
  obtain ⟨W, hr, n, v, s, hEtale, hChart⟩ := charts r
  let A := AffineSpace (Fin n) (Spec (.of ℂ))
  let a : Γ(A, ⊤) := ∏ i ∈ s, AffineSpace.coord (Spec (.of ℂ)) i
  have : IsIntegral A := inferInstanceAs (IsIntegral (AffineSpace (Fin n) (Spec (.of ℂ))))
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ affineSpace_coord_ne_zero i
  have hNonempty : (A.basicOpen a : Set A).Nonempty := by
    apply (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp
    exact fun hBot ↦ ha ((basicOpen_eq_bot_iff a).mp hBot)
  have hOpen : IsOpen (A.basicOpen a : Set A) := (A.basicOpen a).isOpen
  let e := AffineSpace.homOfVector (W.ι ≫ R.hom) v
  have : Etale e := hEtale
  have hCoordinates : e ⁻¹ᵁ A.basicOpen a = W.ι ⁻¹ᵁ j.left.opensRange := by
    rw [hChart, Scheme.preimage_basicOpen_top e a]
    congr 1
    change e.appTop (∏ i ∈ s, AffineSpace.coord (Spec (.of ℂ)) i) = ∏ i ∈ s, v i
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ ↦
      AffineSpace.homOfVector_appTop_coord (W.ι ≫ R.hom) v i
  have hDense : Dense ((W.ι ⁻¹ᵁ j.left.opensRange : W.toScheme.Opens) : Set W.toScheme) := by
    rw [← hCoordinates]
    exact (hOpen.dense hNonempty).preimage e.isOpenMap
  exact closure_mono (Set.image_preimage_subset _ _)
    (mem_closure_image W.ι.continuous.continuousAt (hDense ⟨r, hr⟩))

end Langlands.AlgebraicGeometry
