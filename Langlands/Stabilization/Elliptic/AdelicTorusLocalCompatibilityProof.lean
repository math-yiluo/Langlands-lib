import Langlands.Stabilization.Elliptic.AdelicTorusFiniteComparison
import Langlands.Stabilization.Elliptic.AdelicTorusRealComparison
import Langlands.Stabilization.Elliptic.AdelicTorusLocalizationProof

/-! # Compatibility of local torus duality with adelic reduction -/

namespace Langlands.Stabilization.Elliptic

open LocalTorusComparison TorusTransfer

/-- Natural local torus pairings and the product formula for any normalized
adelic Tate–Nakayama isomorphism. -/
theorem adelicTorusLocalCompatibility : AdelicTorusLocalCompatibilityStatement := by
  intro F _ _
  choose eF hnF heF using finite_family F
  choose eR hnR heR using real_family F
  refine ⟨fun T v => eF v T, fun T w => eR w T,
    fun T hT => ⟨fun v => (heF v T hT).1, fun w => (heR w T hT).1⟩, hnF, hnR, ?_⟩
  intro T hT e he b hb z hz hq S cF cR hf hr hs κ
  let u := fun v => eF v T (cF v) (localComponent F T (finiteDecomposition F v) κ)
  let d := fun w => eR w T (cR w) (localComponent F T (realDecomposition F w) κ)
  refine assemble F T adelicTorusLocalization hT e he S cF cR hs
    (graph_of_projection F T hb hf hr hq) κ u d ?_ ?_
  · intro v
    exact finite_comparison F T hT κ v (cF v) (u v)
      (((heF v T hT).2 κ (cF v) (u v)).mpr rfl)
  · intro w
    exact real_comparison F T hT κ w (cR w) (d w)
      (((heR w T hT).2 κ (cR w) (d w)).mpr rfl)

end Langlands.Stabilization.Elliptic
