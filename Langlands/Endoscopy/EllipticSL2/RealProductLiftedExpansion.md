# Expanding lifted products at regular and singular points

Use a number field $K$, a finite set $S$ of finite places and a finite tuple $r$ of distinct real places. Let $D$ be a family of `Presentation`s of the real torus tests for the images of a radicand $d$. Write $\omega(y)$ for the product `weight D y`. The row $v$ ranges over rational regular norm-one points with finite coordinates in $W$. Choose lifts $\sigma(v)$ of their real components, and lifts $\kappa(k)$ above prescribed torus tuples $z(\pi(k))$ for a finite index set of $k$.

`liftedExpansion` sums two terms on a lifted test $g$ paired with a finite Schwartz–Bruhat test $f$.

* The regular term sums $b(v) Q(v) f(v_S)\operatorname{read}_D(g,\sigma(v))$ over the support of a complex coefficient vector $b$. The row factor $Q(v)$ is a complex unit.
* The other term sums $c_k(f)\operatorname{read}_D(g,\kappa(k))$, where each $c_k$ is a finite sum of point masses on the local norm-one locus in $W$.

## Descent and uniqueness

`liftedExpansion_eq` applies `read_transport` to the inverse transport of $g$. The result is `torusExpansion` on `descendPair` with coefficients
\[
 \tilde b(v)= b(v) Q(v) \omega(\sigma(v)),\qquad
 \tilde c_k=\omega(\kappa(k)) c_k.
\]
`scaleRegularMass` preserves support and is inverted by reciprocal factors. `scaleLiftMass` is surjective by multiplying each mass by its own reciprocal weight. This calculation allows arbitrary projected tuples $z$.

For `liftedExpansion_eq_iff`, take $W$ open, at least one selected real place, $d$ nonsquare at each selected real place, and $z$ a finite family of distinct tuples with zero imaginary coordinates. Two expansions on the same presentation agree on all pure lifted tests exactly when $\tilde b$ agrees and the sums of $\tilde c_k$ over each fibre of $\pi$ agree. The lifts, row factors and indexing of the fibres can vary. Composing with `ascendPair` recovers equality on ordinary tests by `descendPair_ascendPair`, so the result follows from `torusExpansion_eq_iff`.

## Comparison with the group

`matching_liftedExpansions_iff` assumes in addition that $d$ is nonsquare over $K$, with Haar measures on the real groups and tori, the group Borel structure, real unit parameters $a,t$ and signed Jordan measures $A$. It characterizes equality of the source and lifted expansions on **every** pair of finite combinations satisfying `LiftedAgreement` at the given regular lifts.

* The source regular coefficients and $\tilde b$ have the same pushforward under `traceRow`, which retains the finite local points and the real half traces.
* At each finite point, the source Jordan coefficients satisfy `CalibratedOrbits` for the masses $\tilde c_k$. Thus one collects the weighted masses above each $z(j)$ and multiplies by the product of the local signs and real transfer factors divided by the respective Jordan measure scales.

The proof reduces regular agreement by `liftedAgreement_iff` and transports both linear combinations through descent. Every ordinary torus combination occurs, by pushing it forward along `ascendPair`. `matching_expansions_iff` then gives both implications. The comparison concerns finite expansions and does not assert that a given global orbital integral admits such an expansion.
