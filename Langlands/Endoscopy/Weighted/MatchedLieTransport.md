# From a matched Weil cycle to a pinned Lie factor

This module applies [descent on a common orbit](PinnedClassDescent.md) to a [pinned Lie target](PinnedLieTarget.md) in the comparison of Waldspurger §5.4. The group data are those of [matched expansions](MatchedExpansion.md). The same pinned factor is used throughout the family.

## Character

For a pointed orbit transport, `CharacterTransport` specifies a torus realizing the source stabilizer, a torus morphism giving the stabilizer map, and a dual projection adjoint to the kernel inclusion. On geometric cocharacters the projected degree-one coordinate of the Weil cycle is required to give the diagram parameter on the image cocharacter in the target lattice.

`projected` uses the Weil coboundary relation and the fact that projection kills the differential to prove invariance. `pullback` evaluates the target parameter on the cocharacter obtained by postcomposition. The two directions of the lattice identification cancel. Given the restriction of the transfer character, `pulls` then invokes [Tate transport](OrbitTateTransport.md) to prove character pullback on first cohomology.

## Factor and integral

`ClassDescent.matched_at_point` compares the group coefficient at one refined class before choosing a face. It identifies the source lift by injectivity, applies the pinning formula at a geometric transporter, and substitutes the two extension formulas into `moved_factor`. The character restriction on the Levi then gives the identity by `OrbitExpansion.refinement`. In particular this calculation requires no nonemptiness assumption on the set of faces.

`ClassDescent.MatchedFamily` places such expansions in pinned coordinates, with the character data above and a common reading of the Lie vectors used in each weighted integral. `family` uses the character restriction from the matched expansion to supply the pullback for every twist. `expansion` is the resulting factor expansion at the integral points. For the refined index $(x,t)$ on twist $y$, `pointwise` gives

$$C.\mathrm{factor}(y,x)\,\omega(a_{x,t}) =
    \kappa_y\,d\bigl(\mathrm{point}_y(x,t)\bigr).$$

Here $a_{x,t}$ is the chosen refining transporter and the point is the pinned vector for its inverse action on the projected Lie representative. The proof uses the orbit transport identity at the geometric transporter of this vector and cancels the nonzero target base value. The multiplier is the matched scalar times the source to target base value ratio, independent of $x,t$.

## Absolute normalization

`Normalization` specifies root and pinning transport, the two extension coset conditions, and equality of the relative constant with that at a reference pinning. Under the Frobenius test at this single reference, `scalar_one` uses the Lie root product and inverse splitting class comparisons to identify the base values. The coset formulas and the reference comparison give $\kappa_y=1$. `normalized` specializes the pointwise formula. With the regular comparison, the integral expansion and finite indices, `groups` gives the sum over the unscaled pinned rows.

The results require the indicated matching, transport, coset, relative constant and reference data. They do not assert that every contributing diagram admits them.
