# The tautological chart of a quotient

Let `G` be flat and locally of finite presentation over `S` and act on
`Z` on the left. For a section `z` of `Z`, `QuotientObject.orbit G z`
is the regular torsor with the equivariant map sending the unit to `z`.
The formula `comp_orbit` evaluates it on every test scheme. Its proof
uses equivariance at the unit and the identity `g * 1 = g`.

`orbitHomEquiv` identifies arrows from this pair to a pair `(P, a)`
with sections `s` of `P` satisfying `a(s) = z`. An arrow gives its value
at the unit. A section gives its orbit isomorphism by `ofSection`, and
composing that isomorphism with `a` gives the orbit map of `z` by
equivariance. The two inverse identities follow from `trivializationEquiv`.

Taking the identity of `Z` under the base change adjunction gives
`tautologicalSection` over `Z.left`. Its orbit for the group pulled back
to `Z.left` is `QuotientObject.chart G Z` in the fibre over `Z`.

`QuotientChartStatement` is the presheaf version of the section
calculation, formulated for the pseudofunctor `QuotientObject.quotient`.
For every test `T` and every pair `Q` over it, the fibre of this chart
should be represented by `Q.P.X` over `T.left`. On a further test over
`T`, a point of that torsor should determine both the map to `Z` by its
image under the equivariant map and the comparison isomorphism by the
orbit formula. This explains the internal statement, which requires a
natural isomorphism on the whole slice. The file proves the calculation
for a fixed base and states the presheaf assertion. Neither affineness of
`G` nor a descent hypothesis on the quotient enters this assertion.
