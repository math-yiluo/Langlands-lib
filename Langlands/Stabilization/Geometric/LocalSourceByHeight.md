# Applying a compact row at the height of a geometric argument

The almost compact orbital functions of Arthur, *A stable trace formula
III. Proof of the main theorems*, §3, pp. 28–29, can be evaluated one
height at a time. This module gives a linear construction for a family
of distribution rows $W_y$ indexed by the height $y$ of the source Levi.
For example, each row can use a different compact slice of the ambient
test. No compatibility of these rows under central translation is assumed
or deduced here.

`SourceHeight.restrictHeight` transposes the operation of cutting a
compact class to height $y$. On a distribution supported at a single
semisimple parameter $c$, `restrictHeight_at` shows that it is the
identity at the height of $c$ and zero elsewhere. Indeed, the height
is locally constant in the parameter, so the cut at that height leaves
the regular germ unchanged. The slice formula gives the other heights.

`finite_rows` uses finite semisimple support and induction on sums from
individual fibres. Thus only finitely many terms contribute to
`geometricRows`, the linear map sending a geometric distribution
$\delta$ to the sum of $W_y(\delta_y)$ over heights. `byHeight` chooses a
linear extension to the whole dual for use with `Evaluations.Germs`.
Its values on geometric distributions are independent of the extension
by `byHeight_apply`.

`byHeight_fibre` and `byHeight_row` reduce evaluations at a single
parameter and at a regular point to the corresponding row. To prove
`byHeight_germs`, choose the local representative supplied by the germ
condition on the row at the height of the given parameter. It works
on the full singular fibre by `byHeight_fibre`. It works on nearby
common regular rows by local constancy of the height and `byHeight_row`.
