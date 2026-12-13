import Langlands.Representation.RealReductive.InvariantIntegralRegularityReductionStatement
import Langlands.Representation.RealReductive.InvariantIntegralConvergence
import Langlands.Representation.RealReductive.InvariantIntegralCompactSupport
import Langlands.Representation.RealReductive.InvariantIntegralNormalizer
import Langlands.Representation.RealReductive.InvariantIntegralSchwartzBound

/-!
# The regularity of the invariant integral from its inputs

The regularity of Harish-Chandra's invariant integral (`InvariantIntegralRegularityStatement`,
Wallach 1988, 7.4.8–7.4.10, printed pp. 247–250) follows from the integrability of the regular
orbital weight, the parametric regularity theorem on compact Cartan subgroups, the continuity
of the constant term and the reduction of the invariant integral to a Levi factor. Each clause
of the target is a theorem of the imported modules:

* absolute convergence at the regular points:
  `integrable_centralizingOrbitFunction_of_mem_rhoCoverRegularSet`;
* the smooth extension to `H̃''`: the extension across the walls of the compact imaginary
  roots (`exists_noncompactRegular_smooth_invariantIntegral`) restricted to `H̃''`, which lies
  in the set where no noncompact imaginary root character is `1`;
* the Schwartz bounds: `invariantIntegral_schwartzBound`;
* compact support: `hasCompactSupport_invariantIntegral`;
* the smoothness across the walls of the compact imaginary roots:
  `exists_noncompactRegular_smooth_invariantIntegral`;
* the normalizer clauses: `invariantIntegral_normalizer_clauses`.

The regularity theorem on compact Cartan subgroups for a single Schwartz function
(`CompactCartanInvariantIntegralStatement`) is a premise of the reduction statement that this
proof does not use: its parametric form covers it.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

universe u v

open RealReductiveGroup

/-- **The regularity of the invariant integral from its inputs** (Wallach 1988, 7.4.8–7.4.10;
Bouaziz 1994, 3.3.1). -/
theorem invariantIntegralRegularityReduction :
    InvariantIntegralRegularityReductionStatement.{u, v} := by
  intro h0 _ h1' h2i h2ii 𝔸 _ _ _ _ _ G _ _ _ R hR 𝔥 h𝔥 P hP d μ _ μH _ _ ν hc
  specialize h0 𝔸 G R
  obtain ⟨hn1, hn2⟩ := invariantIntegral_normalizer_clauses hR h𝔥 hP d μ μH ν hc
  refine ⟨fun f hf x hx => integrable_centralizingOrbitFunction_of_mem_rhoCoverRegularSet hR
      h0 h𝔥 hP d μ μH ν hc hf hx, fun f hf => ?_,
    fun word r hr => invariantIntegral_schwartzBound h0 h1' h2i h2ii hR h𝔥 hP d μ μH ν hc word hr,
    fun f _ hfc => hasCompactSupport_invariantIntegral R hR h𝔥 P ν hfc,
    fun f hf => exists_noncompactRegular_smooth_invariantIntegral h0 h1' h2i h2ii hR h𝔥 hP d μ μH
      ν hc f hf, hn1, hn2⟩
  obtain ⟨E, hEs, hEe⟩ := exists_noncompactRegular_smooth_invariantIntegral h0 h1' h2i h2ii hR h𝔥
    hP d μ μH ν hc f hf
  exact ⟨E, fun x hx => hEs x (rhoCoverImaginaryRegularSet_subset_noncompactRegularSet P hx),
    hEe⟩

end Langlands.RealReductive

end
