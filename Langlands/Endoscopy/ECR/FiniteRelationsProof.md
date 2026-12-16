# Endoscopic character relations for the two-point example

`Langlands.Endoscopy.ECR.Example.finiteRelations` proves all five clauses of
`FiniteRelationsStatement` by evaluating the finite sums in
[the two-point model](Example.md). The tests and matching rule come from
that model. The argument uses only its packet and transfer data.

## Ambient distribution and principal comparison

Write $f_0=f(\mathrm{false})$ and $f_1=f(\mathrm{true})$ for any full test.
Both Arthur dimensions are one, so the sum defining $s_\psi$ is empty.
On a class represented by $s$, the descended determinant evaluates to
$\det(s)$ by definition of the quotient lift. Expanding the two packet
occurrences with index two gives `ambient_sum`,

$$
D_\psi(s,f)=\tfrac12\bigl(\operatorname{sign}(\det(s))(f_0-f_1)+(f_0+f_1)\bigr).
$$

The determinant at zero is zero. At `outer` it is one, since the only
nonzero coordinate is at `true` and its block has dimension one. Hence the
signs are $1$ and $-1$, respectively. Simplifying yields
$D_\psi(0,f)=f_0$ (`at_zero`) and $D_\psi(\mathrm{outer},f)=f_1$
(`at_outer`). For ECR1, principal matching identifies the extended
character with the value of the connected test at `false`. Applying
`at_zero` to its zero extension gives precisely the required equality.

## Endoscopic products and independence

For the positive factor of `innerData`, `connected_sum` applies `at_zero`
to the ambient packet. A connected test $h$ vanishes at `true` by its
support property, so $h_0=\sum_x h(x)$. For the negative factor of
`innerData` and both factors of `outerData`, `trivial_sum` uses index one
and the single occurrence of the trivial packet. Its character evaluates
to $h_0+h_1=\sum_x h(x)$.

Thus in each case, for any pair of connected tests, distributivity gives

$$
\left(\sum_x h_+(x)\right)\left(\sum_y h_-(y)\right)
=\sum_x\sum_y h_+(x)h_-(y).
$$

Matching identifies this double sum with $f_0$ in `inner_ecr` and $f_1$
in `outer_ecr`. These are the respective ambient values calculated above.
The two ECR2 statements retain the prescribed support conditions on $f$,
although the calculation only needs matching and the connected factor tests.
Finally, `independent` applies the corresponding ECR2 equality to each of
two matching pairs for the same allowed $f$. Both products equal the same
$D_\psi(s,f)$, proving independence for each split.
