import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicSections
import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemeLocalValues

/-!
# Complex analytic functions on smooth scheme points

A function on the complex points of a complex scheme that is complex analytic in the sense of
`IsComplexAnalyticAt` (near a point, an analytic function of finitely many local regular values)
is analytic for the manifold structure `smoothSchemePointCharts` on the points of a smooth
scheme of pure relative dimension. Consequently a scalar holomorphic section on the complex
points of a Zariski open `W'` gives an analytic function on the points of each open subscheme
`W ≤ W'`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped Manifold ContDiff
open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold

namespace Langlands.Cohomology.ArtinComparison

attribute [local instance] rationalSchemeTopology

variable {R : Over (Spec (.of ℂ))} {n : ℕ}

/-- Let `R` be a complex scheme that is smooth of pure relative dimension `n` over `Spec ℂ`. A
function on the complex points of `R` that is complex analytic (`IsComplexAnalyticAt`) at the
image of an identity-test point `p₀` gives, through `rationalPointEquiv`, a function analytic at
`p₀` for the manifold structure `smoothSchemePointCharts`. -/
theorem contMDiffAt_of_isComplexAnalyticAt (hR : SmoothOfRelativeDimension n R.hom)
    {f : complexPoints R → ℂ} {p₀ : RationalPoint ℂ R}
    (hf : IsComplexAnalyticAt f (rationalPointEquiv ℂ R p₀)) :
    letI := smoothSchemePointCharts hR
    ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) ω (fun p => f (rationalPointEquiv ℂ R p)) p₀ := by
  let _ := smoothSchemePointCharts hR
  obtain ⟨U, hU, m, a, F, hF, hev⟩ := hf
  rw [Equiv.symm_apply_apply] at hU
  have hΦ : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω
      (fun p : RationalPoint ℂ R => fun i =>
        complexLocalValue R U (a i) (rationalPointEquiv ℂ R p)) p₀ := by
    rw [contMDiffAt_pi_module_iff]
    intro i
    refine contMDiffAt_of_pointEval hR U (a i) _ (fun p hp => ?_) p₀ hU
    change localValue R U (a i) ((rationalPointEquiv ℂ R).symm (rationalPointEquiv ℂ R p)) = _
    rw [Equiv.symm_apply_apply, localValue_of_mem _ hp]
  have hFΦ := ContMDiffAt.comp p₀ hF.contDiffAt.contMDiffAt hΦ
  refine hFΦ.congr_of_eventuallyEq ?_
  let _ := schemePointTopology ℂ R ℂ
  have hc : ContinuousAt (Y := complexPoints R)
      (fun p : RationalPoint ℂ R => rationalPointEquiv ℂ R p) p₀ :=
    (rationalSchemePointHomeomorph ℂ R).continuous.continuousAt
  exact hc.tendsto.eventually hev

/-- A complex point of an open subscheme `W`, as a complex point of `R` in an open `W' ≥ W`. -/
def openOverPoint {W W' : R.left.Opens} (h : W ≤ W') (q : RationalPoint ℂ (openOver ℂ R W)) :
    complexZariskiOpen R W' :=
  ⟨rationalPointEquiv ℂ R (q ≫ openOverι ℂ R W), by
    change ((rationalPointEquiv ℂ R).symm (rationalPointEquiv ℂ R _)).left
      (IsLocalRing.closedPoint ℂ) ∈ W'
    rw [Equiv.symm_apply_apply]
    exact h (mem_of_openOverι W q)⟩

/-- Let `R` be a complex scheme that is smooth of pure relative dimension `n` over `Spec ℂ`, and
let `W ≤ W'` be Zariski opens of `R`. A scalar holomorphic section on the complex points of `W'`
is analytic on the identity-test points of the open subscheme `W`, for the manifold structure
`smoothSchemePointCharts` of `W`. -/
theorem contMDiff_holomorphicSection (hR : SmoothOfRelativeDimension n R.hom)
    {W W' : R.left.Opens} (h : W ≤ W')
    (s : complexHolomorphicSections R (complexZariskiOpen R W')) :
    letI := smoothSchemePointCharts (smoothOfRelativeDimension_openOver hR W)
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) ω (fun q => s.1 (openOverPoint h q)) := by
  let _ := smoothSchemePointCharts hR
  let _ := smoothSchemePointCharts (smoothOfRelativeDimension_openOver hR W)
  intro q₀
  have hs : (complexHolomorphicLocal R).pred s.1 := s.2
  obtain ⟨g, hg, he⟩ := hs (openOverPoint h q₀)
  have hι := contMDiff_rationalSchemePointsMap (smoothOfRelativeDimension_openOver hR W) hR
    (openOverι ℂ R W)
  have h1 : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) ω
      (fun p : RationalPoint ℂ R => g (rationalPointEquiv ℂ R p)) (q₀ ≫ openOverι ℂ R W) :=
    contMDiffAt_of_isComplexAnalyticAt hR hg
  refine (h1.comp q₀ (hι q₀)).congr_of_eventuallyEq ?_
  let _ := schemePointTopology ℂ R ℂ
  have hc : ContinuousAt (Y := complexPoints R) (fun q : RationalPoint ℂ (openOver ℂ R W) =>
      rationalPointEquiv ℂ R (q ≫ openOverι ℂ R W)) q₀ :=
    ((rationalSchemePointHomeomorph ℂ R).continuous.comp hι.continuous).continuousAt
  filter_upwards [hc.tendsto.eventually he] with q hq
  exact hq (openOverPoint h q).2

end Langlands.Cohomology.ArtinComparison
