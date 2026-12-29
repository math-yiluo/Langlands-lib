# Determining the reference lifts by twisted traces

For an oriented representative $X$ and a unitary lift $U$, write $T_U(f)$ for `orientedTrace X U (-1) f`. Throughout, assume connected real points and a compact Cartan. The product

$$
P_X(f,g)=T_U(f)T_U(g)
$$

is independent of $U$. Indeed `UnitaryLift.twistEquiv` expresses any other lift as a component character twist of $U$. Each trace acquires the same factor $\nu(-1)$ whose square is one. The definition `traceProduct` takes a lift as input and `traceProduct_independent` proves this independence.

## One row

Assume the measure is Haar. Then the negative component trace as a function of the test determines the lift. By `exists_orientedTrace_ne_zero` some test has nonzero trace. Equality on this test forces the comparing character to take the value one at $-1$, so it is trivial.

For an arbitrary proposed function $b$ on the tests, `existsUnique_orientedTrace_iff` proves that there is a unique lift with trace $b$ exactly when $P_X(f,g)=b(f)b(g)$ for all pairs of tests. Take a test $f$ with nonzero trace. The identity for $(f,f)$ gives $T_U(f)=\pm b(f)$. The identities for $(f,g)$ force this same sign for every $g$. In the negative case twist by the inclusion of the signs in the complex units.

## A family of rows

Given one reference lift in each row, assume the support signs parametrize the oriented classes bijectively. `existsUnique_traceTransform_iff` characterizes the existence of a unique family of reference lifts producing the alternating transform of a proposed array $b(f,X)$ for all tests and dual signs at component $-1$. The condition is the product identity in each row. The proof first uses `traceTransform_iff` and then chooses the unique solution in each row. This does not establish the product identity for any particular geometric array.

For uniqueness alone, `traceTransform_injective` needs only finiteness of the oriented classes in addition to the presentation and chart data. Even a single fixed dual sign suffices when all tests are available. To compare two families, write the second as character twists of the first. Interpolate a test on which the first family of traces is one in a selected row and zero elsewhere. Only this row contributes on either side. The alternating pairing is a unit, so equality forces the comparing sign in the selected row to be one. Repeat for every row. This concerns changes of the reference lifts, with the extension labels held fixed.
