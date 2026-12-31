# The twist group in relative characters

For a morphism $i:I\to G$ of connected reductive groups over a number field,
assume the map on algebraic fundamental groups is onto. The group isomorphism
`Parameter.Relative.twistEquiv` identifies the twists for `Singular.dualCentreMap`
with `Singular.kottwitzGroup` in additive notation. The isomorphism restricts
characters to the kernel of the fundamental group map. It needs no ellipticity
or finiteness assumption.

The proof compares the definitions from `ParameterLifts` and `RelativeCentre`.
Given a geometric quotient class projecting to a fixed character, a lift along a
group homomorphism in `Singular.liftableAt` is precisely a fixed representative
of this class. Indeed, `character_surjective` converts the lift into an additive
point and `TwistProjection` detects equality modulo the ambient centre and
fixedness along the homomorphism. Applying this to every finite and real place
and applying `Parameter.mem_twists_iff_fixed_lifts` from `TwistLifting` proves `mem_iff_twist`. The geometric
lift in the definition of the Kottwitz group supplies the representative for
the inverse direction of the bijection. Injectivity comes from `projectClass_injective`.

`twistEquiv_apply` identifies the underlying character, independently of the
choice used to package its membership in the Kottwitz group. `hasBoundary_iff`
uses this description to translate `Singular.HasBoundary` to `Parameter.Relates`.
Both use the equation $f(z_g)=g b-b$ for the same lift $b$ and the same
continuous cocycle $z$, where $f$ is the map on centre points. Equality of
cocycles is checked on their values. Uniqueness in `ParameterBoundary` then gives
`connecting_iff`, which identifies the connecting map with this boundary relation.
