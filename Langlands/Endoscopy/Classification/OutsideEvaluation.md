# A product distribution on the span of complementary tests

`OutsideEvaluationStatement` is an internal algebraic step for the local
products in Arthur §7.4 and Mok §8.4. A linear form on each local
Schwartz–Bruhat space prescribes values `D` on tests supported on the
specified open subgroup. There is also a linear form `L` on the remaining
test space `T.tests`.

Assume that the coordinates `A` attain all tuples of points in the open
subgroups together with arbitrary remaining points. Let `S.tests` equal
`A.testSpan T`, the span of tensors of local identity tests with members of
`T.products`. Then exactly one complex linear form on `S.tests` takes the
value

$$
\left(\prod_i D_i(t_i)\right)L(b)
$$

on the function represented by $(t,b)$ for every such generator. This is
well-defined on functions even when their tensor expansions are nonunique.
`OutsideCoordinates.Evaluates` specifies these values on every generator,
including those for which membership in `S.products` has not been imposed.
The assertion is algebraic. It does not identify the result with any stable
trace distribution.
