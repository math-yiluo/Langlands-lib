# Mixed orbital integrals from products of quotients

The ordered transfer equation compares two orbital sums on a common
regular index. To test the span of the matching image, `OrderedRegular`
also uses a positive row and a negative row with independently chosen
indices. `ProductRows.mixed` proves the required evaluation on pure
tensors from correspondences of classes, measures and orbit maps.

For a pair of terms \(a,b\), `ProductOrbit` asks for a measurable
equivalence from the product of their stabilizer quotients to the
auxiliary quotient by the neutral centralizer. It must preserve the
specified quotient measures and identify orbit points under the given
coordinate map. Both measures on the product side must be s-finite. The
product of the two weights is compared with a scalar supplied separately.

`ProductRows` uses one auxiliary regular point \(p\) and one scalar \(c\)
per pair of row indices. It identifies the pairs of terms with the chosen
rational representatives in the stable class of \(p\). For a representative
\(q\) it requires the scalar in `ProductOrbit` to be \(c\) times the square
root of the discriminant downstairs at the projection of \(q\). This
condition uses regularity in the auxiliary group. It does not require
regularity relative to the source.

The proof of `ProductOrbit.integral` evaluates the tensor distribution
on a pure tensor, combines the integrals by the product measure formula
and changes variables on the auxiliary quotient. Equality of orbit points
then identifies the two integrands. `ProductRows.mixed` expands the
finite sums in `LocalGroup.orbital`, reindexes by the correspondence of
representatives and sums these identities to obtain \(c\) times the
normalized stable orbital integral.

For the original diagonal equations, `Classes.ProductTarget` uses the raw
scale of `OrderedOrbital` and its given correspondence of representatives.
`Classes.SourceOrbits` compares source points on the quotient by the full
twisted centralizer and uses the scale times the raw transfer factor as
the weight. The two lemmas `targetTest_of_product` and `sourceTest_of_orbits`
deduce the integrand identities of `OrderedOrbital` by evaluating the
given pullbacks. The source lemma uses triviality of the twisting character.
