# Holomorphy for exchanges of swapped tempered rows

`coTemperedHalfShift` proves
[`CoTemperedHalfShiftStatement`](CoTemperedHalfShift.md). For either
$x=-1/2$ or $x=1/2$ it gives holomorphy of the normalized transposition
on $(P,Q)$ at $(x,0)$ and on $(Q,P)$ at $(0,x)$. Both assertions use the
given additive character and its supplied self-dual measure. Holomorphy
is in the two independent complex exponents.

## From the parameter to the row

`swappedHead` applies `assemblyOfFull` to the given full correspondence.
For the resulting supercuspidal correspondence, `rowLabel_tempered`
computes the labels of a positive-dimensional tempered member and its
swap as a pair of sums of transposed Tadić rectangles on unitary
cuspidal data. `IsTadicTransposePair.sum` adds these pairs over the
family, retaining multiplicities. By `HasParameter.rowLabelHead` the
actual representation of the swapped row is a Langlands head for the
second sum. This step only needs the parameter of the given row.

## The centered product

`centeredProduct` lists the rectangles of the second sum as
$a(A_i,B_i)^{\rho_i}$ using `IsTadicTransposePair.exists_fin`.
Each has positive degree. Their degrees add to the rank of the row by
additivity and the degree formula for a Langlands head. They therefore
give a block shape for the normalized induction.

For each rectangle choose a Langlands head by `multisegmentHeadExistence`.
By `exists_isSpeh_of_isLanglandsHead` it is isomorphic, after identifying
the ranks, to the Speh representation of a centered string of length
$A_i$ on the discrete series of segment length $B_i$.
`spehUnitarizability` gives unitarizability of each such factor.
Bernstein's `bernsteinUnitaryProductIrreducibility` makes their normalized
product irreducible and unitarizable. Then
`irreducibleLanglandsHeadProduct` makes it a head of the sum of the
rectangles. `multisegmentHeadClassification` identifies this product
with the given representation. The same isomorphism transfers the
positive invariant form to that representation.

## The two orders

`exchange` uses irreducibility of the two Arthur rows and
`TwoFactorCommutativity.isAdmissible_of_isIrreducible` for admissibility.
The products just constructed use only the Speh alternative of
[`unitaryHolomorphy`](../../Representation/NormalizedIntertwining/UnitaryHolomorphyProof.md).
All the shifts of the Speh factors within their rows are zero, so
Mœglin–Waldspurger's bound permits $\varepsilon=1$. For the two blocks
the sole ordered pair of distinct indices is $0<1$. Thus at $(a,b)$ the
required inequality is
$$
\operatorname{Re}(a-b)>-1.
$$
The proof takes the holomorphy conclusion of that theorem for
`rankOneBlocks` and `Equiv.swap 0 1`. In the two applications the
differences are $x$ and $-x$. Each is strictly greater than $-1$ in
real part for both choices of $x$. No comparison of the twisted actions
or of the normalizers for the mixed middle term enters the proof.

## Sources

* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
  relations and co-tempered A-packets of classical groups*, v3,
  Proposition 4.5.2, proof on p. 96, the exchanges with the two
  half-shifted factors. `agikms-2410-13504-v3-pdf`, SHA-256
  `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
* Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.10,
  proposition and the definition of $e(\pi)$ on p. 639.
  `moeglin-waldspurger-1989-residual-spectrum`, SHA-256
  `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
