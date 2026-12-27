# Changing the base of a universal framed family

These are derived lemmas for using a rigidification as in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §4.5.6 and Proposition 4.5.7,
pp. 62–63, on a specialized base. They apply to `MarkedTests` over a
scheme $B$.

`changeBase` restricts the tests to a scheme $T$ over $B$ by composing
with the forgetful functor from schemes over $T$ to schemes over $B$.
If $P$ on the test $U$ is universal, `universal_changeBase` proves that
`pullFamily` on $U\times_B T$ is universal. The classifying map is the
adjoint of the classifying map on the original tests. The comparison
of iterated restriction with direct restriction preserves the frame,
so existence and uniqueness of the classifying map pass through this
adjunction. Thinness is inherited on each test.

`Comparison` consists of equivalences on the framed groupoids for each
test together with existence of isomorphisms comparing restriction on
each object. This is enough to compose comparisons using `trans` and to
transfer existence of a universal family on the same parameter scheme by
`Comparison.universal`. Take a preimage of the universal object, use
fullness to lift a classifying arrow and use the comparison to detect
every classifying map. Faithfulness transports thinness. No coherence of
chosen comparison arrows is required for these claims.
