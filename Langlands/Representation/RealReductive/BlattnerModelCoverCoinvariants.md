# Strict coinvariant weights under a covering

`strictCoinvariants_descend` transports the strict inequality in the model of
`BlattnerModel`, with the unnormalized quotient weights of Wallach (1988),
§4.3.5, printed p. 116. The half sum counts restricted roots with their
multiplicities as in Knapp (1986), Ch. VII, printed p. 168.

For any minimal parabolic pair downstairs, lift the pair to the covering
group. `restrictedRootEquiv` uses the differential to identify the restricted
root spaces, since the bracket equations correspond under the split component
isomorphism. The transported forms have the same values on the respective
regular elements, giving a bijection of positive roots. This preserves the
closed chamber and the half sum by reindexing its finite sum, using equality
of the dimensions of the root spaces.

The differential maps the nilradical upstairs into the one downstairs by
summing the root space inclusions. Extending scalars and applying the
transported Lie action therefore carries the first nilradical power into its
downstairs counterpart on the common module space. A nonzero functional
annihilating the latter also annihilates the former. It remains an
eigenfunctional with the pulled back weight. Evaluate the strict inequality
upstairs on the lift of the given nonzero chamber element and use the half sum
comparison to conclude.
