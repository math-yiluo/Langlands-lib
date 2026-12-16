# Rational representatives in two geometric orbits

`Langlands.Ngo.Counting.RationalComparisonStatement` is a reduction for the passage between §1.5.1 and the proof of Proposition 8.2.5 in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), pp. 14 and 144–145.

On the first side a group `Γ` acts on `B` by automorphisms and on `X`, and `B` acts on `X`. Fix a `Γ`-fixed base point `x`. For each rational class in its geometric orbit, `R` chooses a transporter whose endpoint represents that class. On the second side `G` acts on `Y` with compatible automorphisms `σ` of `G` and `θ` of `Y`. Write `y` for the image of `x` under the given bijection `f` of fixed points.

The hypotheses identify the two fixed groups by `E`, and match the transport equations on fixed points under `E` and `f`. For each fixed point, membership in the `B`-orbit of `x` must agree with membership of its image in the `G`-orbit of `y`. These are comparisons on rational points. The intended actions are the Galois action on separable points and Frobenius on points over the Laurent series field with algebraically closed residue field. Their geometric groups can differ.

The conclusion gives transporters `g c` with endpoints the images under `f` of the chosen endpoints. It supplies elements `j c` of the stabilizer of `y` equal to `(g c)⁻¹ σ(g c)`. For any `a` with `a⁻¹ σ(a)` in that stabilizer there is exactly one class `c` for which the fixed group of `σ` carries `a • y` to `g c • y`. This is the representative condition in `TwistPartitionStatement`. Identifying the characters on the two cohomology groups is a separate matter.
