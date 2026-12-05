import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicSections

/-! # Holomorphic germs and open immersions -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Opposite Topology TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

variable {X R : Over (Spec (.of ℂ))}

private theorem complexLocalValue_transport {U V : X.left.Opens} (h : V = U)
    (a : Γ(X.left, U)) (x : complexPoints X) :
    complexLocalValue X V (X.left.presheaf.map (eqToHom h).op a) x =
      complexLocalValue X U a x := by
  subst V
  simp

/-- Holomorphy of a scalar function at a point in the image of an open immersion can be
checked after pulling it back to the source. -/
theorem IsComplexAnalyticAt.of_openImmersion_pullback (j : X ⟶ R) [IsOpenImmersion j.left]
    {f : complexPoints R → ℂ} {x : complexPoints X}
    (hf : IsComplexAnalyticAt (f ∘ (schemePointTopCatFunctor ℂ ℂ).map j) x) :
    IsComplexAnalyticAt f ((schemePointTopCatFunctor ℂ ℂ).map j x) := by
  let jℂ := (schemePointTopCatFunctor ℂ ℂ).map j
  obtain ⟨U, hx, m, a, F, hF, hf⟩ := hf
  let W := j.left ''ᵁ U
  let b : Fin m → Γ(R.left, W) := fun i => (j.left.appIso U).inv (a i)
  have hb (i : Fin m) (z : complexPoints X) :
      complexLocalValue R W (b i) (jℂ z) = complexLocalValue X U (a i) z := by
    change complexLocalValue R W (b i) ((schemePointTopCatFunctor ℂ ℂ).map j z) = _
    rw [complexLocalValue_map]
    have h := ConcreteCategory.congr_hom (j.left.appIso_inv_app U) (a i)
    change j.left.app W (b i) =
      X.left.presheaf.map (eqToHom (j.left.preimage_image_eq U)).op (a i) at h
    rw [h, complexLocalValue_transport]
  have hxW : jℂ x ∈ complexZariskiOpen R W := by
    let p : RingPoint ℂ X ℂ := x
    change ((rationalPointEquiv ℂ R).symm (p ≫ j)).left (IsLocalRing.closedPoint ℂ) ∈ W
    change ((rationalPointEquiv ℂ X).symm p).left (IsLocalRing.closedPoint ℂ) ∈ U at hx
    rw [rationalPointEquiv_symm_left] at hx
    erw [rationalPointEquiv_symm_left]
    exact ⟨p.left (IsLocalRing.closedPoint ℂ), hx, rfl⟩
  refine ⟨W, hxW, m, b, F, ?_, ?_⟩
  · change AnalyticAt ℂ F (fun i => complexLocalValue R W (b i) (jℂ x))
    simpa only [hb] using hF
  · have hj : IsOpenEmbedding jℂ := isOpenEmbedding_schemePointMap ℂ ℂ j
    change ∀ᶠ z in 𝓝 (jℂ x), f z = F (fun i => complexLocalValue R W (b i) z)
    rw [← hj.map_nhds_eq x]
    change ∀ᶠ z in 𝓝 x, f (jℂ z) = F (fun i => complexLocalValue R W (b i) (jℂ z))
    filter_upwards [hf] with z hz
    simpa only [Function.comp_apply, hb] using hz

end Langlands.Cohomology.ArtinComparison
