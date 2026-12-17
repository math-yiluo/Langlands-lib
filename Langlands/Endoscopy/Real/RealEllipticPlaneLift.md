# A Clifford product for simultaneous plane scalings

In the paired quadratic space of `RealEllipticClifford`, write \(L_i,R_i\)
for the Clifford images of the coordinate vectors. To construct a lift of
`EllipticPosition.torus` we first seek an even element that intertwines the
vectors with the diagonal action. This calculation uses only the Clifford
relations in the paired basis.

The generators square to zero. Their anticommutator is one for opposite
members of a pair and zero otherwise. Thus \(P_i=L_iR_i\) is idempotent and
reversion sends it to \(1-P_i\). The relations give
\[
 P_iL_i=L_i,\quad L_iP_i=0,\quad P_iR_i=0,\quad R_iP_i=R_i.
\]
Moving an outside generator past both factors of \(P_i\) gives two minus
signs, so the idempotents commute.

For any finite set of planes \(S\) and complex coefficients, `partialLift`
is the product
\[
 D_S(a)=\prod_{i\in S}\bigl(1+(a_i-1)P_i\bigr).
\]
The commuting factors allow `Finset.noncommProd` in the Clifford algebra.
Idempotence gives multiplicativity in each parameter, and the product
respects pointwise multiplication. The grade involution fixes each factor.
Its reverse times itself is \(a_i\) as a scalar. Induction by insertion then
gives \(\operatorname{rev}(D_S)D_S=(\prod_{i\in S} a_i)1\).

For unit parameters and the full set, `partial_gen` moves a generator past
the product. Isolating its plane leaves commuting factors. The displayed
relations give \(D L_i=a_i L_i D\) and \(D R_i=a_i^{-1}R_i D\). These
identities allow a common scalar normalization to norm one without changing
the vector action.
