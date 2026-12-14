import Langlands.Shimura.Unitary.KottwitzRegularChartFromCore
import Langlands.Shimura.Unitary.KottwitzRelativeWeights
import Langlands.Shimura.Unitary.KottwitzAmbientUnit
import Langlands.BaseChange.Unitary.SimilitudeCoordinateMatching

/-! # The regular fundamental lemma for the common multiplier chart -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

open Langlands.BaseChange.Unitary Langlands.HarmonicAnalysis Langlands.LocalField
namespace Langlands.Shimura.KottwitzLocal

universe u v w t
attribute [local instance] RelativeCM.cmCharZero RelativeCM.cmValRel RelativeCM.cmLocal

private theorem core_on_factor
    (core : ∀ (F : Type (max u v w t)) [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
      [IsNonarchimedeanLocalField F] (n : ℕ) [NeZero n],
      UnramifiedSimilitudeRegularFundamentalLemma.{max u v w t, max u v w t,
        max u v w t, max u v w t, max u v w t, max u v w t, max u v w t} (F := F) (n := n))
    {F : Type u} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (D : UnramifiedSimilitudeDatum.{v,v,max v t,max v t,max u t,max u t,u} F n)
    (f : SchwartzBruhat D.base.G) (φ : SchwartzBruhat D.upper.G) (h : IsNormPair D f φ) :
    RegularStableMatching D f φ := by
  let X := Copy.small.{u,max u v w t} F
  let e := ModelCopy.equivalence X D
    (fun i => Copy.small.{max u t,max u v w t} (D.extension.B i))
    (fun i => Copy.small.{v,max u v w t} (D.base.unitary.B i))
    (fun i => Copy.small.{max v t,max u v w t} (D.upper.unitary.B i))
  exact e.matching (core X.K n _ _ _ (e.normPair h))

/-- Relative regular base change implies both regular identities on the Kottwitz chart. -/
theorem regularSimilitudeFundamentalLemmaOfCore :
    RegularSimilitudeFundamentalLemmaOfCore.{u,v,w,t} := by
  intro core _
  constructor
  · intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ n p _ c θ Φ hΦ l X B φ
    let : NeZero n := ⟨X.rank_pos.ne'⟩
    apply RelativeCM.regular_of_matchingExtensions c X.cmUnramified X
    refine RelativeCM.matchingExtensions_of_weighted c X.cmUnramified X ?_ _ _
      (RelativeCM.relative_weighted c X.cmUnramified X B φ)
    intro i
    exact core_on_factor.{u,v,w,t} core _
  · intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ n p _ c θ l X
    let : NeZero n := ⟨X.rank_pos.ne'⟩
    exact RelativeCM.regular_of_matchingExtensions c X.cmUnramified X _ _
      (RelativeCM.unit_matchingExtensions c X.cmUnramified X)

end Langlands.Shimura.KottwitzLocal
