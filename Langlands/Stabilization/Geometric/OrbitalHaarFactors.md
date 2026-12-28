# Recovering the Haar measures of the local centralizers

The normalization of regular orbital products used in Arthur,
*A stable trace formula III*, §3, pp. 39–41, motivates the following
converse to forming a product of centralizer measures.

Let \(C\) be the product of closed subgroups \(L_i\) in a finite
product of locally compact second countable groups \(G_i\). Suppose
the image of a bi-invariant Haar measure \(\eta\) on \(C\) is a
product of sigma-finite measures \(\mu_i\) on \(G_i\).
`local_haar_image` proves that each \(\mu_i\) is itself the image
of a bi-invariant Haar measure on \(L_i\).

Choose compact identity neighborhoods \(T_j\) in the ambient groups.
For a fixed \(i\), write \(B(S)\) for the part of \(C\) with coordinate
\(i\) in \(S\) and all other coordinates in their respective \(T_j\).
The formula for product measures gives

\[
  \eta(B(S))=\mu_i(S)b,\qquad b=\prod_{j\ne i}\mu_j(T_j).
\]

The set \(B(T_i)\) is a compact neighborhood of the identity in
\(C\), so both \(b\) and \(\mu_i(T_i)\) are finite and positive.
Taking \(S=G_i\setminus L_i\) proves concentration on \(L_i\).
Pull back \(\mu_i\) along the subgroup inclusion. Left and right
multiplication by elements supported at coordinate \(i\) preserve
the conditions at all other coordinates, so cancellation of \(b\)
proves both invariances. The compact neighborhood over \(T_i\)
establishes the Haar condition.

For a `HaarFamily` satisfying `At` on an orbital lift, `exists_local`
applies this argument to the centralizer and uses the existence
theorem for the Weil integral formula to obtain local quotient
measures. `reference` chooses one such measure per local argument
whenever possible and retains the supplied measure elsewhere.
`reference_compatible` proves that the first case applies at every
coordinate of every admissible tuple when `OnLifts` holds.

Consequently `HaarFamily.factors` expresses the measured-to-basis
ratio as one scalar per stable class times a product of fixed local
weights. The hypotheses are coverage of the regular classes and the
product Weil normalization on the original lifts for the chosen
covariant family. The local quotient measures and their compatibility
are derived within the proof.
