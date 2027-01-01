# Lifting complementary squares with one prescribed coordinate

The shifted component average of Arthur §7.4 and Mok §8.4 needs one
complementary vector that works for all tuples at the variable places.
Only its shifted origin must be nonzero. `OutsideWitnessStatement` gives an
internal linear algebra reduction for this choice.

Use the covering coordinates, tensor span, level admissibility, finite local
sources and remaining trace data of `OutsideCharacterStatement`. Assume that
statement, the multiplier and product evaluation criteria it uses, the
nonvanishing theorem for factored origins and the root criterion on the two
spaces. Then there is a linear character $\Lambda$ with the required tensor
values and a root $u$ of `S` with $\Lambda(u^**u)\ne0$.

For **any** index type $C$ with a zero and any linear relation
$V\subset S.\mathrm{tests}\times\mathbf C^C$, `SquareValues` requires that
each tensor of local identity tests with a remaining square $f^**f$ admits
a vector $O$ in the relation with that test. Its coordinate $O(0)$ must
be the product of the local values times the normalized sum of traces on
the remaining square. No other coordinate is prescribed by `SquareValues`.

Under this condition every $s$ in `S.tests` admits such a vector with
$O(0)=\Lambda(s)$. In particular, the same previously chosen square gives
a vector nonzero at the origin for any such relation. Existence of a
comparison relation satisfying the generator condition is a separate issue.
