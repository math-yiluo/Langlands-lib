# Generation of the identity component by one-parameter subgroups

`Langlands.Geometry.Manifold.OneParameterSubgroupGenerationStatement` is the
proposition that in every real Lie group the values of the one-parameter subgroups
generate the connected component of the identity.

## Setting

The statement quantifies over a finite-dimensional real normed space `E` and a group
`G` with a topology, a charted space structure modelled on `E`, and a real Lie group
structure `LieGroup 𝓘(ℝ, E) ∞ G` for the model with corners `𝓘(ℝ, E)` (no boundary):
multiplication and inversion are smooth. No countability or compactness hypothesis
is made on `G`, and `G` need not be connected.

A smooth one-parameter subgroup is a map `c : ℝ → G` that is smooth
(`ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c`) and satisfies `c (s + t) = c s * c t` for all real
`s` and `t`; this forces `c 0 = 1`. Such a map is `t ↦ exp (t X)` for the tangent
vector `X = c'(0)` at the identity, so the set of values `c 1` is the image
`exp(𝔤)` of the exponential map of the Lie algebra `𝔤` of `G`.

## Conclusion

The subgroup generated algebraically (`Subgroup.closure`, not a topological closure)
by the set `{c 1 | c a smooth one-parameter subgroup}` has as underlying set the
connected component `connectedComponent (1 : G)` of the identity. Equivalently, every
element of the identity component is a finite product `exp X₁ ⋯ exp Xₘ`, and every
such product lies in the identity component.

## Source

Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd edition (2015), Corollary
3.47, printed p. 71 (PDF p. 83), with proof on printed p. 72 (PDF p. 84): every
element of a connected matrix Lie group is a finite product of exponentials. The
proof cuts a path from the identity into short pieces whose successive quotients lie
in a neighbourhood of the identity on which the exponential map has an inverse.

The statement here is the same fact for an arbitrary finite-dimensional real Lie
group. The usual argument: the exponential map is a local diffeomorphism at `0`, so
the generated subgroup contains a neighbourhood of the identity and is open, hence
also closed; it is connected, being the union of the connected sets
`exp([0,1]X₁) ⋯ exp([0,1]Xₘ)` that contain the identity. Wallach, *Real Reductive
Groups I* (1988), uses the fact in this generality in the proof of Proposition 1.6.6
(stated on printed p. 34, PDF p. 54), whose last step on printed p. 35 (PDF p. 55) is
that "exp(𝔤) generates G as a group" for a connected Lie group `G`.

Registered sources: `hall-2015-lie-groups-lie-algebras-representations`, SHA-256
`34397d9e69a8ccb87153a944278f54df2c7a9bebbf04411e01b37c2e2cd1410e`;
`wallach-1988-real-reductive-groups-i`, SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.

## Use

`Langlands.Global.AdelicL2BoundedInfinitesimalIntertwiningStatement` concludes that
certain bounded operators commute with the archimedean right translations along every
smooth one-parameter subgroup of `G(F_∞)`. This statement turns such commutation into
commutation with all of the identity component of `G(F_∞)`.
