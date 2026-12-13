# Orbital integration with a common product reference

For an isomorphism $e:A\times B\to R$ of topological groups,
`productReference` pushes the product of the supplied measures to $R$.
If the factors are two-sided Haar measures then the result is also a
two-sided Haar measure under the stated countability and finiteness
hypotheses. `exists_productReference_scale` applies uniqueness of right
Haar to compare a supplied measure on the reference centralizer $R$ to
this normalization by a positive scalar.

Suppose a map from $R$ to an ambient group splits in product coordinates
as a pair of measurable maps on $A$ and $B$. Then `map_smul_productReference`
computes its pushforward by composition and `Measure.map_prod_map`. The
same comparison scalar works for every such map, so both sides of a
matching problem can use one scalar.

`smul_integral_eq_slice_of_reference` specializes this computation to
embedded centralizer measures. It applies the scaled quotient comparison
and Fubini formula of `SimilitudeLeviOrbitalProduct`, yielding an iterated
orbital integral for any test integrable on the full orbit.
