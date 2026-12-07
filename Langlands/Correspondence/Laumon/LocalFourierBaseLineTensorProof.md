# Twists of the local Fourier transforms by unramified lines

The module `Langlands.Correspondence.Laumon.LocalFourierBaseLineTensorProof` proves
`LocalFourierBaseLineTensorStatement` (module
`Langlands.Correspondence.Laumon.LocalFourierBaseChange`) as `localFourierBaseLineTensor`, at the
universe of the finite field. For every finite field `k`, prime `ℓ ≠ char k`, additive character
`ψ` of `k` and unramified `ℓ`-adic character `χ` of the absolute Galois group of `k((t))`, with
unramified line `L`:

- the compatible system of the local Fourier transforms carries a system of twists of vanishing
  cycles on the chart `localFourierChart k` (`IsVanishingBaseLineSystem`), for all coefficient
  objects and coefficient changes;
- for every phase `φ` there is a natural isomorphism `κ` between the local kernel of `C ⊗ L|_η`
  and the local kernel of `C` tensored with the pullback of `L` along the chart, and through `κ`
  every trivialization of the line at the closed point induces an isomorphism from the stalk
  complex of `F(V ⊗ L)` to that of `F(V)` that multiplies the arithmetic action by `χ`
  (`IsChartUnramifiedTwist`).

## Proof

The theorem is the implication `localFourierBaseLineTensorReduction`
(`Langlands.Correspondence.Laumon.VanishingBaseLineReduction`, proving
`LocalFourierBaseLineTensorReductionStatement`) applied to the results proving its three premises,
all stated in `Langlands.Correspondence.Laumon.VanishingBaseLineReductionStatement`:

1. `vanishingBaseLineSystem` (`Langlands.Correspondence.Laumon.VanishingBaseLineSystemProof`,
   proving `VanishingBaseLineSystemStatement`): on every chart over the end trait, a system `S` of
   maps on the vanishing cycles that is functorial, equivariant and compatible with coefficient
   changes, with a family `θ` that is a system of twists of vanishing cycles for `S`;
2. `unramifiedStrictLine` (`Langlands.Correspondence.Laumon.UnramifiedStrictLineProof`, proving
   `UnramifiedStrictLineStatement`): the unramified line of `χ` is dualizable and trivial on
   every strict chart, and the arithmetic action of `σ'` on a trivialization acts on the stalk
   cohomology at the lift of a rational point as multiplication by `χ(σ')`;
3. `localFourierKernelBaseLine`
   (`Langlands.Correspondence.Laumon.LocalFourierKernelBaseLineProof`, proving
   `LocalFourierKernelBaseLineStatement`): for every phase, the local kernel of `C ⊗ W₀|_η` is
   naturally isomorphic to the local kernel of `C` tensored with the pullback of `W₀` along the
   chart.

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Source

Laumon (1987), (2.5.2), printed p. 165; Henniart (1988), §4.3.
