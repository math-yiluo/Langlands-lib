# The common kernel of the roots of a chamber-point Levi

Let \(H\) lie in the split component of a minimal pair \(P_0\), and let \(P\) be `P₀.chamberPointParabolic hmin H`. The theorem `chamberPointRootKernel` identifies the split component of \(P\) inside that of \(P_0\) with the common kernel of the positive roots \(\alpha\) satisfying \(\alpha(H)=0\).

The positive eigenspaces of the adjoint action of the regular element of \(P_0\) lie in its nilradical. The involution carries each positive root space to its negative root space, and the zero eigenspace is the zero root space by regularity. Together these spaces span the Lie algebra. The centralizer of \(H\) is the sum of the root spaces for \(\alpha(H)=0\), since distinct eigenspaces of the adjoint action of \(H\) are independent. An element of the minimal split component centralizes this sum exactly when the indicated roots vanish on it. Negative roots impose the same equations as their positives.

The corollary `exists_positive_vanishingRoot_of_splitProj_eq_zero` applies to a nonzero direction orthogonal to the split component of \(P\). If its values on the vanishing positive roots are nonnegative, at least one of those values is strictly positive.

This identifies the complementary chamber directions used in the maximal zero-face argument of Langlands, *On the classification of irreducible representations of real algebraic groups* (1973), Lemma 4.10. [Langlands, UBC typeset edition](https://sunsite.ubc.ca/DigitalMathArchive/Langlands/pdf/irred-ps.pdf)
