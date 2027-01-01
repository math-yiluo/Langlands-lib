# The complementary character at the shifted origin

`OutsideCharacterStatement` is an internal construction for the auxiliary
products in Arthur §7.4 and Mok §8.4. The finite coordinates carry local
values on identity tests. Each `OutsidePlace.Source` requires an extension
to a linear functional on all local tests and one of the three hypotheses
`Single`, `Bounded`, `Enlarged` from `OutsideProduct`.

On the remaining second countable group with inversion-invariant Haar
measure, `T.TraceData` supplies finitely many unitary actions $R_j$ with
trace-class operators on the roots of `T`. One distinguished unit vector is
fixed by a subgroup $K$, and `T.SeparatesOff K` provides the positive seed
and multipliers. The normalization $d$ is nonzero. Distinct indices can
carry the same action.

Assume the coordinates cover the required tuples, `S.tests` is the tensor
span, and the admissibility condition for the levels holds. Given the
multiplier criterion and the product evaluation theorem, the statement
constructs a linear functional on `S.tests` with `S.FactoredOrigin`. For
every tensor represented by local tests $t_i$ and a remaining test $b$ in
the span of mixed root products, `OutsideCoordinates.Characters` gives

$$
\Lambda(t\otimes b)=\left(\prod_i p_i.\mathrm{value}(t_i)\right)
\left(d\sum_j\operatorname{tr}(R_j(b))\right).
$$

The intended construction uses the integrated convolution identity and
linearity of trace on the trace-class ideal. Only the values on the
remaining product span matter for this formula. The statement leaves the
choice of local data and the equality with a stable comparison to separate
arguments.
