import Langlands.Analysis.SeveralComplex.CartanCube.Exhaustion
import Langlands.Analysis.SeveralComplex.CartanCube.Oka
import Langlands.Analysis.SeveralComplex.CartanCube.AffineSpaceChart
import Langlands.Analysis.SeveralComplex.CartanCube.StripChart

/-! # Cartan section lifting on `ℂ^κ × Δ`

The relative affine space `affineSpaceOver κ (complexAffineSpaceOfCoordinates ι)` has the
polynomial ring in `κ ⊕ ι` as its ring of global functions, so the polynomial coordinates form a
global holomorphic chart onto `ℂ^(κ ⊕ ι)`. Precomposing with the biholomorphism of
`ℂ^κ × strip^ι` onto `ℂ^κ × Δ` given by a rescaled hyperbolic tangent in each base coordinate
gives a chart whose domain is exhausted by compact cubes. The section lifting theorem for an
exhaustion by cubes then proves `ComplexCartanPolydiscSectionLiftingStatement`. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open TopologicalSpace CategoryTheory Opposite
open Langlands.Cohomology.ArtinComparison _root_.AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology

/-- The relative affine space over complex affine space is smooth over `Spec ℂ`. -/
instance smooth_affineSpaceOver_complexAffineSpace (κ ι : Type) [Finite κ] [Finite ι] :
    Smooth (affineSpaceOver κ (complexAffineSpaceOfCoordinates ι)).hom := by
  change Smooth ((𝔸(κ; 𝔸(ι; Spec (.of ℂ))) ↘ 𝔸(ι; Spec (.of ℂ))) ≫
    ((𝔸(ι; Spec (.of ℂ)) ↘ Spec (.of ℂ)) ≫ 𝟙 _))
  infer_instance

/-- Section lifting over the image of a holomorphic chart whose domain is exhausted by cubes,
each contained in the interior of the next: an epimorphism of coherent holomorphic modules is
surjective on sections over the image of the chart domain, provided Oka's coherence theorem
holds on `ℂ^σ`. -/
theorem exists_lift_of_chart {P : Over (Spec (.of ℂ))} {σ : Type} [Fintype σ]
    (hOka : OkaProperty (stdHol (σ → ℂ))) (c : HolChart P σ) (C : ℕ → Cube σ)
    (hC : ∀ m, (C m).toSet ⊆ interior (C (m + 1)).toSet) (hCY : ∀ m, (C m).toSet ⊆ c.Y)
    (hYC : ∀ x ∈ c.Y, ∃ m, x ∈ (C m).toSet) {G F : SheafOfModules.{0} (holR P)} (p : G ⟶ F)
    (hG : G.IsCoherent) (hF : F.IsCoherent) (hp : Epi p) :
    Function.Surjective (p.val.app (op (c.Φ c.Y))) := by
  classical
  intro t
  obtain ⟨s, hs⟩ := exists_lift_of_exhaustion hOka C hC hCY hYC (c.homT p)
    (c.coherent_T (M := G)) (c.coherent_T (M := F)) (c.locSurj_homT p) t
  exact ⟨s, hs⟩

variable (κ ι : Type) [Fintype κ] [Fintype ι]

/-- The polynomial coordinates of the relative affine space over complex affine space. -/
abbrev relAffinePolyEquiv : MvPolynomial (κ ⊕ ι) ℂ ≃ₐ[ℂ]
    AffineCoordinateRing ℂ (affineSpaceOver κ (complexAffineSpaceOfCoordinates ι)) :=
  relPolyEquiv κ (complexAffineCoordinateAlgEquiv ι)

variable {κ ι}

/-- The strip chart of `ℂ^κ × Δ`: the polynomial chart precomposed with the strip coordinates
`ℂ^κ × strip^ι → ℂ^κ × Δ`, where `Δ` is the polydisc of centre `c₀` and radius `r`. -/
def stripChart (c₀ : ι → ℂ) {r : ℝ} (hr : 0 < r) :
    HolChart (affineSpaceOver κ (complexAffineSpaceOfCoordinates ι)) (κ ⊕ ι) :=
  (holChartOfPoly (relAffinePolyEquiv κ ι)).precomp stripSet (polySet c₀ r) le_top
    (stripMap c₀ r) (stripInv c₀ r) (mapsTo_stripMap c₀ hr) (mapsTo_stripInv c₀ hr)
    (fun _ hx => stripMap_stripInv c₀ hr hx) (fun _ hξ => stripInv_stripMap c₀ hr hξ)
    (fun _ hξ => analyticAt_stripMap c₀ hξ) (fun _ hx => analyticAt_stripInv c₀ hr hx)

lemma stripChart_Y (c₀ : ι → ℂ) {r : ℝ} (hr : 0 < r) :
    (stripChart (κ := κ) c₀ hr).Y = stripSet := rfl

/-- The strip chart covers exactly the inverse image of the polydisc under the projection. -/
theorem stripChart_Φ_Y (c : complexPoints (complexAffineSpaceOfCoordinates ι)) {r : ℝ}
    (hr : 0 < r) :
    (stripChart (κ := κ) (complexAffineCoordinateHomeomorph ι c) hr).Φ
        (stripChart (κ := κ) (complexAffineCoordinateHomeomorph ι c) hr).Y =
      (Opens.map (complexPointMap (affineSpaceOverProj κ (complexAffineSpaceOfCoordinates ι)))).obj
        (complexAffinePolydisc ι c r) := by
  rw [HolChart.Φ_Y]
  ext y
  change (y ∈ (⊤ : Opens _) ∧ polyCoord (relAffinePolyEquiv κ ι) y ∈ polySet _ r) ↔
    complexAffineCoordinateHomeomorph ι
        (complexPointMap (affineSpaceOverProj κ (complexAffineSpaceOfCoordinates ι)) y) ∈
      Metric.ball (complexAffineCoordinateHomeomorph ι c) r
  rw [mem_polySet, Metric.mem_ball, dist_pi_lt_iff hr]
  simp only [polyCoord_relPolyEquiv_inr, complexAffineCoordinateHomeomorph_apply, dist_eq_norm]
  exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

end Langlands.Analysis.SeveralComplex.CartanCube

namespace Langlands.Cohomology.ArtinComparison

open TopologicalSpace CategoryTheory Opposite _root_.AlgebraicGeometry
open Langlands.Analysis.SeveralComplex.CartanCube

/-- Cartan's Theorem B in its section-lifting form on `ℂ^κ × Δ`: an epimorphism of coherent
holomorphic modules is surjective on sections over the inverse image of an open coordinate
polydisc. -/
theorem complexCartanPolydiscSectionLifting : ComplexCartanPolydiscSectionLiftingStatement := by
  intro κ ι _ _ c r hr G F p hG hF hp
  rw [← stripChart_Φ_Y (κ := κ) c hr]
  exact exists_lift_of_chart (okaProperty_of_poly (relAffinePolyEquiv κ ι)) _ stripCube
    stripCube_subset_interior (fun m => stripCube_subset_stripSet m)
    (fun _ hx => exists_mem_stripCube hx) p hG hF hp

end Langlands.Cohomology.ArtinComparison
