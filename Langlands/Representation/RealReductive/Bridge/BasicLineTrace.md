# Covariant traces of basic representations along a line

Module `Langlands.Representation.RealReductive.Bridge.BasicLineTrace`.

The basic trace families of `HarrisCommonBasicTraceExpansionStatement` need traces that are
entire functions of a complex coordinate. This module restricts the holomorphy of induced traces
(`InducedTraceHolomorphyStatement`, a hypothesis `hS91` below) to a complex line of continuous parameters, and records two general facts about traces. The
content is internal to the Library.

## Results

- `HasTraceOn.unique`: the trace of `f` on a subgroup is unique. The integrated operator is
  determined by its values on vectors, and the trace is the trace of that operator.
- `continuous_of_action_eq_smul hπ S c hc`: if a subgroup `S` acts on a nonzero continuous
  Hilbert representation by the scalars of a character `c : S →* ℂˣ`, then `c` is continuous.
  Its values are the coefficients `⟪x, π(a) x⟫ / ⟪x, x⟫` of a nonzero vector `x`, and inversion
  in `ℂˣ` is handled through `c a⁻¹`.
- `ParabolicPair.exists_lineTrace hR hS91 P hδ χ hχ hcov α hα μ hμ f`: for basic data
  `(P, δ, ν₀)` of a group of inner type, a continuous character `χ` of the split component
  with `exp ν₀(H) = χ(exp H)⁻¹` on `𝔞_G` (`hcov`), and a direction `α` vanishing on `𝔞_G`, there
  is an entire function `T` with `T s` the trace of the `χ`-covariant test function `f` on
  `π_{δ, ν₀ + s α}` (on the zero group, for the Haar measure `μ`). Proof:
  `InducedTraceHolomorphyStatement` gives a holomorphic trace function on the space
  `P.centralSplitAnnihilator` of parameters vanishing on `𝔞_G`; compose it with
  `s ↦ s • α`.

The general fact `hasTraceOn_zero_of_subsingleton` (traces on a zero space vanish) is in
`Langlands.Representation.RealReductive.HilbertRepresentationIsometry`.
