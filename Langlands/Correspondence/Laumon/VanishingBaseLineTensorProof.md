# Twists of vanishing cycles by lines from the base

The module `Langlands.Correspondence.Laumon.VanishingBaseLineTensorProof` proves
`VanishingBaseLineTensorStatement` (module `Langlands.Correspondence.Laumon.LocalFourierBaseChange`)
as `vanishingBaseLineTensor`, at the universe of the finite field. On every chart
`f : X ⟶ Spec (endRing k)` over the end trait of a finite field `k`:

- there are a compatible system `S` of maps on the vanishing cycles (`S.IsSystem`) and a family
  `θ` of comparisons `Φ(B ⊗ W₀|_X) ⟶ Φ(B) ⊗ Li^* W` forming a system of twists of vanishing
  cycles for `S` (`IsVanishingBaseLineSystem`), for all coefficient objects and coefficient
  changes;
- for every prime `ℓ ≠ char k`, every unramified `ℓ`-adic character `χ` of the absolute Galois
  group of `k((t))` and every rational point `x₀` of `X` over the closed point, the unramified
  line `L` of `χ` has a trivialization on the strict chart, and every trivialization induces an
  isomorphism of stalk complexes at the lift of `x₀` from `Φ(B ⊗ L)` to `Φ(B)` that multiplies
  the arithmetic action by `χ` (`IsChartUnramifiedTwist`).

## Proof

The theorem is the implication `vanishingBaseLineTensorReduction`
(`Langlands.Correspondence.Laumon.VanishingBaseLineReduction`, proving
`VanishingBaseLineTensorReductionStatement`) applied to the results proving its two premises,
both stated in `Langlands.Correspondence.Laumon.VanishingBaseLineReductionStatement`:

1. `vanishingBaseLineSystem` (`Langlands.Correspondence.Laumon.VanishingBaseLineSystemProof`,
   proving `VanishingBaseLineSystemStatement`): on every chart over the end trait, a system `S` of
   maps on the vanishing cycles that is functorial, equivariant and compatible with coefficient
   changes, with a family `θ` that is a system of twists of vanishing cycles for `S`;
2. `unramifiedStrictLine` (`Langlands.Correspondence.Laumon.UnramifiedStrictLineProof`, proving
   `UnramifiedStrictLineStatement`): the unramified line of `χ` is dualizable and trivial on
   every strict chart, and the arithmetic action of `σ'` on a trivialization acts on the stalk
   cohomology at the lift of a rational point as multiplication by `χ(σ')`.

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Source

SGA 7 XIII (1.4.2.2), (2.1.1)–(2.1.2), printed pp. 97–100; Laumon (1987), (2.5.2), printed
p. 165; Henniart (1988), §4.3.
