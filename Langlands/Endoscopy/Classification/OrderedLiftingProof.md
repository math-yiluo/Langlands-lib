# Matched lifts for the ordered Jacquet comparison

`orderedLifting` proves the three parts of
[`OrderedLiftingStatement`](OrderedLifting.md). The argument uses the
[orbital matching equations](OrderedLevi.md) and the form of the trace
identities in [`OrderedCuts.Lifts`](OrderedJacquet.md). The final implication
assumes exact splitting and the existence of test lifts with the stated
orbital and character formulas at each parabolic.

## Linear choice at a Levi

Fix a parabolic and a Weyl label. Let $R$ and $A$ send source and target
tests, respectively, to their functions of the regular orbital parameter.
`LeviMatches` places $Rh$ in the range of $A$ for each supported $h$.
The proof splits the surjection onto this range and extends its linear
section to a map $T$ on the whole space of functions. Thus $T R$ is defined
on the full source space and satisfies $A(T R h)=R h$ on supported tests,
as `SmoothTransfer` requires. Evaluating such a linear choice gives the
converse.

## Splitting a prescribed match

Suppose $f$ is supported and matches $k$ in `connectedProducts`. By
`PureImage` and the finite sum description of a span, write
$$ k=\sum_j c_j(u_j\otimes v_j) $$
with each tensor admitting a supported match. Scale that match by $c_j$
to get $g_j$. Scaling $u_j$ at the chosen key preserves its support on the
identity component. The transport `Side.atKey` is surjective because it
is transport along an equality of groups. Choose a preimage of $c_j u_j$
as the first connected test and keep the second test fixed. Pointwise
multiplication gives the single tensor $t_j=(c_j u_j)\otimes v_j$, which
matches $g_j$ by linearity of the two orbital maps.

The supported tests form a submodule, so $r=f-\sum_j g_j$ is supported.
For every regular row $\delta$, linearity and the matching equations give
$$ O_\delta(r)=S_\delta(k)-\sum_j S_\delta(t_j)=0. $$
Prepending $r$ paired with a zero tensor recovers the prescribed $f$ and
leaves the sum $k$ unchanged. This also works for an empty initial sum.
Conversely, given a witness to `InImage`, `SplitMatches` presents $k$ as
a sum of tensors each having its own supported match. Each summand is a
generator of the span in `PureImage`.

## A family independent of the characters

Fix a supported Levi test $h$ and matching product tests $k_z$. Write
$F_n(h)$ and $T_{zn}(k_z)$ for the two test lifts. Since the Weyl label
set is finite, the orbital formulas hold simultaneously for all labels
for sufficiently large $n$. At each such $n$, $F_n(h)$ is supported and
$K_n=\sum_z T_{zn}(k_z)$ belongs to `connectedProducts`. For every group
row $\delta$, the shared coefficients give
$$
O_\delta(F_n(h))
=\sum_{z,\gamma} c_{zn\delta}(\gamma) O_{z,\gamma}(h)
=\sum_{z,\gamma} c_{zn\delta}(\gamma) S_{z,\gamma}(k_z)
=S_\delta(K_n).
$$
The middle equality uses Levi matching term by term in the finite sums.
Apply `SplitMatches` to these two tests and choose the empty family below
the orbital threshold. This fixes all the families before any character
labels enter the argument.

For an irreducible label, evaluate the source character identity on the
decomposition of $F_n(h)$. For two irreducible labels, sum the target
identities with their factors $\chi_z^n$ over the Weyl labels. Evaluating
the resulting tensor distribution on the decomposition of $K_n$ gives
the sum of products of traces by `Distribution.tensor_apply_tensor`.
Finally, `Finsupp.induction_linear` extends each eventual equality from
unit basis vectors to virtual characters, one variable at a time on the
product side. Addition requires intersecting only two eventual bounds at
a time. The trace bounds may therefore depend on the virtual characters.
