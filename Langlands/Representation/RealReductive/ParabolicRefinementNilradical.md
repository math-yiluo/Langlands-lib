# The nilradical of a parabolic refinement

Let \(P\) be a parabolic pair of \(G\) and \(Q\) a parabolic pair of \(M_P\).
In the refinement of \(P\) by \(Q\), the nilradical Lie algebra is
\(\mathfrak n_Q\oplus\mathfrak n_P\), and the nilradical subgroup is
the product \(N_QN_P\) in \(G\). These identities give the nilpotent factor
in normalized induction in stages as in Knapp, *Representation Theory of
Semisimple Groups* (1986), Chapter VII, §2, equation (7.5).

The strictly positive eigenvalues of the outer regular element give
\(\mathfrak n_P\). For a joint weight vanishing at the outer regular
element and positive at the inner one, the outer regularity criterion
puts the weight space in the outer Levi. The nonzero inner weight makes
that space trace-orthogonal to the outer split component. Thus the
space lies in the zero Levi of \(P\), where the restricted inner weight
exhibits it as a subspace of \(\mathfrak n_Q\). An inner positive weight
extends to a joint positive weight by vanishing on the outer split
component. The two nilradicals have zero intersection since the
outer regular element acts by zero on the inner Levi and has strictly
positive weights on \(\mathfrak n_P\).
`ParabolicPair.refinementNilradicalEquiv` is addition of these two summands.

For the subgroup identity, write a refined nilradical element as
\(\exp(X+Y)\) with \(X\in\mathfrak n_Q\) and \(Y\in\mathfrak n_P\).
Conjugation by successive inverse powers of the exponential of the
outer regular element fixes \(X\) and contracts \(Y\) to zero. It sends
\(\exp(X+Y)\) to \(\exp X\) in the limit, so
\((\exp X)^{-1}\exp(X+Y)\) is in \(N_P\) by the contraction criterion.
The Lie algebra inclusions and global exponential charts give the
reverse inclusion of the product.
