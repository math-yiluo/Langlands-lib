import Langlands.Endoscopy.CoTempered.ReorderNaturality
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Naturality of reordering by continuation from the Weyl integral -/

namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology MeasureTheory GenericIntertwining

universe g v

/-- A common punctured germ determines the values of two meromorphic
coefficients at any point where both are continuous. -/
theorem eq_at_regular_of_meromorphic_germ {p q : ℂ → ℂ} {s t : ℂ}
    (hp : MeromorphicOn p Set.univ) (hq : MeromorphicOn q Set.univ)
    (hpt : ContinuousAt p t) (hqt : ContinuousAt q t) (h : p =ᶠ[𝓝[≠] s] q) :
    p t = q t := by
  have hs := meromorphicOrderAt_eq_top_iff.mpr (eventuallyEq_iff_sub.mp h)
  have ht := (hp.sub hq).meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ s) (Set.mem_univ t) hs
  have he : p =ᶠ[𝓝[≠] t] q := eventuallyEq_iff_sub.mpr (meromorphicOrderAt_eq_top_iff.mp ht)
  exact tendsto_nhds_unique_of_eventuallyEq hpt.continuousWithinAt hqt.continuousWithinAt he

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {A B : Parabolic G} {w : Lift A B}
  {V : Type v} [AddCommGroup V] [Module ℂ V] [MeasurableSpace w.domain]
  {Y : Reordering w V} {μ : Measure w.domain} {a : ℂ → ℂ}

/-- In the common chamber, applying `Φ` to the right integral gives the
left integral of the transformed section, with the same scalar multiplier. -/
theorem Reordering.Converges.eventually_eq (hc : Y.Converges μ a)
    (hM : IsClosed (A.M : Set G)) :
    ∃ s : ℂ, ∀ᶠ z in 𝓝[≠] s, ∀ f, Y.first z f = Y.second z f := by
  obtain ⟨s, hs⟩ := hc
  refine ⟨s, ?_⟩
  filter_upwards [hs] with z hz
  obtain ⟨hπ, J, J', hJ, hJ', hl, hr⟩ := hz
  intro f
  change B.map (Y.atTarget z) (Y.right z f) = Y.left z (A.map (Y.Φ z) f)
  rw [hr, hl, map_smul]
  apply congrArg (a z • ·)
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨F, hF, hi⟩ := hJ' f x
  have hmap := hi.map (Y.Φ z).toIntertwiningMap
  refine hmap.unique (Plancherel.StandardIntertwining.compactCofinal hM) hπ ?_
  have hj := hJ (A.map (Y.Φ z) f) x
  refine (hasWeylIntegral_iff_of_formula (fun q => Y.Φ z (F q)) ?_).mp hj
  intro n
  rw [hF, Parabolic.map_eval]

/-- The reordering square of AGIKMS, Theorem 6.5.1, Step 5, for matched twists. -/
theorem reorderNaturality : ReorderNaturalityStatement.{g,v} := by
  intro G _ _ _ _ A B w V _ _ _ Y μ a hM hc hreg f
  obtain ⟨s, hs⟩ := hc.eventually_eq hM
  obtain ⟨h, hf, hcoeff⟩ := hreg f
  rw [← hf]
  apply Subtype.ext
  apply Subtype.ext
  funext x
  apply Module.eval_apply_injective ℂ
  apply LinearMap.ext
  intro l
  obtain ⟨hp, hq, hp₀, hq₀⟩ := hcoeff x l
  refine eq_at_regular_of_meromorphic_germ (s := s) hp hq hp₀ hq₀ ?_
  filter_upwards [hs] with z hz
  exact congrArg (fun u => l (B.eval _ u x)) (hz (h z))

end Langlands.Endoscopy.CoTempered.MainDiagram
