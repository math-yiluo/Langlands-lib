# Reversal of a paired cuspidal induction

Let \(E\) be a \(p\)-adic field with its canonical topology. Take a continuous
field automorphism \(\sigma\) over a subfield, with \(\sigma^2=1\), and a
nontrivial continuous unitary additive character \(\psi\) fixed by \(\sigma\).
Write \(\theta\) for the pinned inverse transpose combined with \(\sigma\).

A `CuspidalWord` \(W\) of length \(k\) and total rank \(n\) records an ordered
list of supercuspidal classes of general linear groups over \(E\). Write \(I(W)\)
for normalized induction to \(\mathrm{GL}_n(E)\) of the chosen representatives
and \(W^{\mathrm{rev}}\) for the reversed list. The condition `Paired` means
that the class at position \(k-1-i\) has the same rank as that at \(i\) and is
isomorphic to its pullback by the pinned twist in that rank.

`CuspidalReversalStatement` concerns a paired list of length \(2a\), where
\(a,n>0\), with all ranks equal. Repetitions are allowed. It asserts finite
length of \(I(W)\) and the existence of invertible linear operators \(S,T\)
on \(I(W),I(W^{\mathrm{rev}})\), respectively, implementing \(\theta\) and
fixing every Whittaker functional for the upper unipotent and \(\psi\) on
the sum of adjacent entries. Put \(m=2a-1\). For the pinned cut complex of
\((I(W),S)\), write \(p_m\) for projection from degree \(m\) to the cokernel
of the incoming differential and \(U_m\) for the signed operator in that
degree. There must be an equivariant isomorphism \(e\) from this cokernel
onto \(I(W^{\mathrm{rev}})\) satisfying

\[
  e p_m U_m = (-1)^m(-1)^a\, T e p_m .
\]

## Origin of the comparison

This is a derived comparison for general linear groups. The conventions are
those of AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, §1.4 (p. 18) for Whittaker
normalization, §4.3 (p. 84) for paired factors, and Appendix B.4 (p. 162)
for the signed action. Appendix B.2.3(5) (p. 159) gives the underlying
opposite-induction formula. Remark B.3.4 (p. 161) is relevant here because
the compatibility with the outer automorphism needs a separate argument.

For cuspidal inducing factors, the degree shift in the opposite-induction
comparison is the number \(m\) of cuts between factors. Conjugating the
opposite parabolic to a standard one reverses the factors. The expected
operator comparison uses the map from the cuspidal term to the terminal
quotient, as in `rationalRankMate_component` and `rationalRankInductionIso`.
One needs to identify its action on paired factors with the Whittaker
normalization on both inductions, using the open Whittaker cell. The
orientation of the \(2a-1\) cuts changes by \(a-1\) transpositions. Its
sign is \((-1)^{a-1}=(-1)^m(-1)^a\), giving the displayed scalar before
the alternating trace contributes its own factor \((-1)^m\).
