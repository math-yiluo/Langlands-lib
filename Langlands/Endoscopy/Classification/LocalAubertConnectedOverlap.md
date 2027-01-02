# Connected values at the selected factors

This is an internal reduction for the ordered identity in AGIKMS §5.4,
Theorem 5.4.1 (pp. 102–103), using the convention for the two factors in
§1.6 (pp. 21–22). The tempered input is `TemperedThrough n`, the range
used from Hypothesis 5.1.1 (p. 97).

The ambient ordered identity reads each factor on its connected component.
For a selected factor of positive degree that is also tempered,
`ConnectedOverlap` asks for a product chart at the zero split, a normalized
principal comparison at the positive key of that split, and the virtual
ordered comparison there with the two bounds and co-tempered parameters.
The negative key has degree zero. No comparison at any other split of
the factor enters this condition.

`connected_of_characters` uses the two tempered identities through the
degree of the factor. Additivity of degrees gives this bound for both
keys of the zero split. `connected_of_overlap` specializes it to a
tempered range with multiplicity freedom. The proof writes the two
readings as linear forms on tests.
The product chart generates the connected tests, so it suffices to compare
the forms on its generators. The tempered ordered identity gives the
reference value. The virtual ordered identity and the correction of the
Aubert sum give the constructed value. The two principal tests have
preimages. The lemma `principal_cast` in `LocalAubertSelected` identifies
the corresponding readings using the principal comparisons and the tempered identity. Temperedness here follows from the block
inclusions in the presented parameter.

`side_of_characters` requires the two tempered identities only through
the degree of a positive tempered side. `side_of_connected` specializes
it to the full tempered range. The proof uses the degree-zero principal calculation for the
negative key and casts the connected equality to the chosen factor. At a
factor of degree zero it uses the endpoint assignment directly. Outside
the tempered locus it uses the assignment of the family there.

`at_connected` applies these two side identities in their given order.
At a tempered ambient key of positive degree the reference tests for all
splits now recover the assignment by the support span and multiplicity
freedom. The determinant action is needed only for that ambient key in
the even orthogonal case. The endpoint uses the rank-zero hypothesis.
The principal and ordered comparisons at the ambient key then give the
prescription, pairing, both character identities and multiplicity freedom
on the same packet. The ambient comparisons, normalization, product
charts and star identity remain inputs to this reduction.
