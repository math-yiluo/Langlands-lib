# A permutation of whole rows on their quotients

`RowComparisonStatement` gives a quotient version of Steps 2 and 3 of the
proof of AGIKMS, Theorem 3.4.2, pp. 74–76. The paper embeds each row
image into the reversed induction. Here one can instead project from
the original induction onto the same image. The intertwiners outside
the rows act on whole rows and can be compared in either realization.

Let \(S\) refine the outer shape \(B\). Within row \(i\) take irreducible
admissible tempered blocks \(\delta_{ia}\) with strictly decreasing real
exponents \(v_{ia}\). Write \(Y_i\) for their normalized twisted product
and \(J_i\) for an irreducible quotient. `RowMaps` consists of any family
\(q_i:Y_i\to J_i\) of intertwining maps. In the image model one takes the
corestrictions of the normalized reversals of the individual rows.

Write \(D\) for the flattened family and \(u(t)_{ia}=t_i+v_{ia}\). Let
\(\sigma\) permute the rows and \(\tau\) permute their entries by moving
each row intact. The two maps below include the inverse equivalences of
induction in stages.

* `fromRows` gives \(d_t:I(D,u(t))\to I(J,t)\) by inducing the \(q_i\).
* `fromPermutedRows` gives
  \(d'_t:I(\tau D,\tau u(t))\to I(\sigma J,\sigma t)\) by inducing
  \(q_{\sigma^{-1}i}\) in the permuted order. `refinementTargetEquiv`
  accounts for the flattened indexing on the target.

The normalized operator for \(\tau\) admits a rational restriction to
\(u(t)\). For any such presentation \(P\) and any normalized presentation
\(R\) for the permutation \(\sigma\) of the quotients, the assertion is
\[
 R_{\rm den}(t)\,d'_t P_{\rm num}(t)f
 = P_{\rm den}(t)\,R_{\rm num}(t)d_t f
\]
for every parameter and every section. Both operators use the same
character and self-dual measure. For applications the relevant features
are that every inversion of \(\tau\) crosses rows, so the shifts \(t_i\)
can separate its two entries, and that the shifted L and epsilon products
must agree exactly. The identity allows a pole of the fine operator at
\(t=0\). Specialization of a composite through a reordering requires a
further argument.
