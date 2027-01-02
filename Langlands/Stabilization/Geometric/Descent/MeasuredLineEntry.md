# A measured transfer entry in the connected case

This module specializes the rational component sum in James Arthur,
*A stable trace formula II. Global descent formulas*, (2.8), p. 25,
to a single ordinary unipotent coordinate when the quotient has simply
connected derived group. It keeps the change of orbital measure in the
transfer entries used in §6 (6.6)–(6.9), pp. 79–82.

A `MeasuredOrbit.Line` consists of a unipotent coordinate $b$ and a
nonzero complex scalar $z$ with transported ordinary distribution equal
to $z$ times the chosen ambient vector. For an orbital label in the same
semisimple block `line_of_orbital` obtains such a line from `exists_line`,
which uses the local quotient measures. If there is no line then
`atLabel_of_no_line` gives zero for every function on the descendant
basis.

Under the simply connected derived hypothesis the full centralizer of
the projected semisimple representative is connected. Its local rational
component groups are trivial, so inner closure gives compatibility for
the original basis. Uniqueness of the scalar and injectivity of ordinary
transport prove `Line.unique`.

For `Line.evaluate`, normalize the descendant basis by $s$. The line
scalar becomes $s(b)z$ and the test function on the basis becomes
$i\mapsto s(i)^{-1}f(i)$. By `normalizedRationalOrbit_of_connected` the
component sum evaluates this latter function at $b$. Cancelling the
normalization gives

\[
  X.\mathrm{atLabel}(e,f)=z f(b).
\]

`Line.transfer` applies the formula to the proper and principal test
transfers of `UnipotentSource.DatumMap`. Zero entries at $b$ suffice for
unmatched data. For matched data the entry at $b$ times $z$ must equal
the parameter factor divided by the order of the datum fibre. The result
is the transfer identity on the full measured source correspondence,
conditional on these individual coordinate identities.
