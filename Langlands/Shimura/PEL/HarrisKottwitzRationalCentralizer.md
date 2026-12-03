# The rational centralizer of a Kottwitz triple

For a rational similitude `γ₀`, `rationalSchemePoint D γ₀` is its section
of the actual rational group scheme `D.rationalGroupScheme`. The
construction takes the diagonal point over `ℚ` and uses the affine-point
comparison for the similitude group, followed by the comparison with
sections over the identity test.

`rationalCentralizer D γ₀` gives the closed representative of the all-test
centralizer of this section, with its inclusion in the actual rational
group scheme. It is the group `I₀ = G_{γ₀}` used in Kottwitz's coefficient
`c₂(γ₀)`. The range of the inclusion on each test scheme is the subgroup
commuting with the pullback of `rationalSchemePoint D γ₀`. Closed
representability follows from separatedness of the rational group scheme.
The definition uses `ClosedRepresentative.ofIsClosedRepresentable` to
retain both the inclusion and its representation property.

This construction works for any rational similitude. The elliptic
point-counting application uses a semisimple rational element and
requires the structural and arithmetic properties of its centralizer.

## Source

R. E. Kottwitz, *Shimura Varieties and λ-adic Representations* (1990),
§2, pp. 164–165, defines `I₀` as the centralizer of `γ₀` in the
rational group. The inclusion induces the map on locally trivial
classes used in `c₂(γ₀)` on p. 172. The construction above uses the
group-scheme centralizer functor on the actual Harris similitudes.
`kottwitz-1990-shimura-varieties-lambda-adic-representations`,
SHA-256 `f64cd2fe4e3e71b844e9787e12cef417d7df2b3417369fbe2c2ce8a50cc262e7`.
