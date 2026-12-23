# Products and inverses of cocycles and characteristic zero

`Langlands.Endoscopy.Rigid.GerbeCocycles` uses the inhomogeneous convention of
`IsTwoCocycle` in `Langlands.Endoscopy.Rigid.GerbeStatement`. For a topological group
`Γ` acting on a commutative group `A`, the pointwise product and inverse of locally
constant `2`-cocycles are locally constant `2`-cocycles. `IsTwoCocycle.mul` and
`IsTwoCocycle.inv` apply the cocycle identity to each factor.

For `IsLocalInvariant F K inv` with `K` a separable closure of `F`, the nonarchimedean
case assumes characteristic zero. In the archimedean case a ring isomorphism identifies
`F` with `ℝ` or `ℂ`. Thus `F` has characteristic zero (`IsLocalInvariant.charZero_base`),
and injectivity of the algebra map gives `IsLocalInvariant.charZero_sepClosure` for `K`.
