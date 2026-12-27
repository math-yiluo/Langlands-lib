# The supplementary definition for split $SL_2$

This is the invariant part of Corollary 3.3 for split $SL_2$, the
diagonal torus and trivial central data. The calculation uses Arthur,
*A stable trace formula I*, §6, (6.1)–(6.5), and *A stable trace
formula III*, §3, (3.1), (3.10), (3.11) and (3.13).

## Quasi-splitness

The split pinning of the special linear group gives a geometric Borel
defined over the ground field. The ambient isomorphism of
`SL2ParabolicData` therefore proves quasi-splitness. At a completion,
compose the inverse of the localization isomorphism with the base
change of the ambient isomorphism and the base change isomorphism of
the standard special linear group. The same pinning argument over
the completion proves `local_quasiSplit` at every place.

## Local and global inversion

`LocalWeightedBases` uses two bases of a common subspace of the dual
of the Levi test quotient. The ordinary weighted forms extend by
linearity to a map $W$ from that subspace to the ambient test dual.
On the full extended basis $B$, the quasi-split supplementary
prescription is $\delta\mapsto W(B_\delta)$. Inversion extends these
values linearly and evaluates on the ordinary basis. The extension is
$W$ by basis uniqueness. This calculation applies to every index,
including singular indices. In particular the difference of (3.1)
is zero on every local test subspace, including $\mathcal H^0$.

Globally `supplementaryData` uses this local difference at every
distinguished place. The product formula has a zero distinguished
factor in each summand, and uniqueness on the span of (3.10) gives
`supplementary_epsilon`. Thus the zero test represents the transform,
with its full collection of invariant coordinates.

For the parabolic distributions `withSupplementary` uses inversion
over the full extended basis for $F_V$. The unique proper standard
Levi is a split torus, so its two coefficient families agree. The
weighted and coefficient identities give equality of the two
parabolic forms on every test.

## Application

`supplementary_application` incorporates the computed place set and
Weyl order. For two-place $M$-cuspidal tests in $\mathcal H^0$ it gives
$$
 V_{\rm fin}(G,M)=\{v\in V : v\text{ finite}\},\qquad
 |W(M)|^{-1}=\tfrac12,\qquad
 I^{\mathcal E}_{\rm par}(f)-I_{\rm par}(f)
   =\tfrac12\widehat I^M(\epsilon_M(f))=0.
$$
Only linearity of the hat trace is needed at zero. The result holds
uniformly in the input invariant weighted distributions, local
ordinary maps and product evaluation. `supplementary_trace` treats
preassigned endoscopic distributions when their transferred rows agree
with the supplementary prescription. These are invariant comparisons.
The stable weighted terms in (3.14) are separate distributions.
