# Principal preimages up to character traces

This is an internal criterion for the connected values of the ordered
factors in AGIKMS, §1.6 (pp. 21–22) and Theorem 5.4.1 (pp. 102–103).
It uses the principal character identity from the tempered input of
Hypothesis 5.1.1 (p. 97).

`InnerMotions` asks that the point transformations used for averaging
on the connected subgroup be given by conjugation in the full group
with modular factor one. This holds for fixed points and for
conjugation by involutions, since the nonnegative modular factor
then squares to one. The conjugating element may lie outside the
connected subgroup.

The proof first checks that extension by zero intertwines the connected
motion with this conjugation, using surjectivity on the subgroup to
handle its complement. The character formula
`Character.distribution_conjugation_modular` and linearity of the
average prove `mean_theta` for every irreducible character.

`FactorEntry.traceImages` restricts a connected test to the subgroup
and averages it there. Its stable class lies in the projected image.
The inverse row correction scales this class before the simultaneous
transfer is lifted. Linearity of extension by zero gives exactly the
matching test for the row normalization. This proves `TraceImages`,
which asks for a test with a principal preimage having the same traces
as the original test.

`connected_of_traceImages` applies equality of traces to both packet
sums. On the lifted test the tempered identity and the normalized
principal comparison identify the readings. The star and virtual
formulas return the connected value on the initial test.
`side_of_traceImages` transports this calculation through the chosen
factor and its twist. This route uses a principal comparison at that
factor and requires no ordered comparison at a further split of it.
