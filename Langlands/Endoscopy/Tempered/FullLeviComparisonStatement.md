# The two component indices in a full Levi comparison

The defining identity for the combined operator in AGIKMS §1.10 p. 30
displays full sums. In the tempered case with trivial Arthur element the
source has coefficient one at each class. The connected modification in
Remark D.2.2 p. 182 divides the source and stable target sums by their
respective component indices. See also the endoscopic character identities
in §1.6 pp. 22–23. `FullLeviComparisonStatement` computes the effect of
these conventions on the inducing representation, before applying the
normalized intertwining integral. It is a conditional comparison, derived
by restriction and twisted character independence.

On a locally profinite full Levi \(M\) with Haar measure \(\mu\), take an
open subgroup \(H\) cut out by a locally constant sign \(\chi\) and a
continuous automorphism \(\theta\) of finite order preserving that sign.
The finite list \(\tau_c\) consists of inequivalent irreducible admissible
representations, permuted up to equivalence by twisting by \(\chi\).
Let \(A_c\) be extensions for \(\theta\). Write
\[
  D(F)=\sum_c\operatorname{tr}(\tau_c(F)A_c).
\]
The full identity assumed is \(D(F)=T(G)\) for `Full` matches, where \(T\)
is a distribution on the full target. For every \(F\) there must be a
common match for \(F\) and \(\chi F\). These are assumptions on the full
transfer, including tests off \(H\).

Identify a group \(L\) with \(H\) through \(\alpha\), respecting Haar
measures and the automorphism \(w\) corresponding to \(\theta\). Split
each restriction \(R_c\) to \(L\) into admissible irreducibles. The
equivalences \(e_c\) identify the occurrence indices \(K_c\) with these
splitting indices, and each occurrence is equivalent to the indicated
\(\pi_{d(c,i)}\). Every label occurs. For connected tests \(f,g\) use
`pull` to put \(f\) in \(L\)-coordinates and `extend` to put \(g\) on
the full target. Denote by \(F_f\) the extension of `pull f` through
\(\alpha\) by zero and put \(G_g=\text{extend}(g)\). The geometric
compatibility assumption is
\[
  \operatorname{Match}(f,g)\ \Longrightarrow\
  \operatorname{Full}(F_f,u G_g).
\]
Here \(u\) is a complex test scaling, independent of the element of the
normalizer used to define the paired operator. The test types and matching
relations are parameters. They allow product orbital sums and the
pullback from product Levi coordinates as in `ClassicalTransferStatement`.

The conclusion gives isomorphisms \(C_d:\pi_d\circ w^{-1}\simeq\pi_d\)
with \(p C_d=A_c p\) for all \(p:\pi_d\to R_c\) intertwining on \(L\).
For positive integers \(s,t\), interpreted as the source and target
indices, every connected match satisfies
\[
 \frac1s\sum_c\sum_{i\in K_c}
  \operatorname{tr}\bigl(\pi_{d(c,i)}(\text{pull}(f))C_{d(c,i)}\bigr)
 = \frac{ut}{s}\,\frac{T(G_g)}{t}.
\]
If the full list is nonempty and the matched source tests span the test
space on \(L\), the identity with factor one holds for all matches
**if and only if** \(ut=s\). Indeed the full sum is nonzero by twisted
character independence and is invariant under weighting by \(\chi\).
It is therefore nonzero on some extension from \(H\). In particular,
for unscaled matching \(u=1\) the two indices must agree. The statement
does not specify which test scaling a particular transfer realizes or
assert existence of a full automorphism for every connected Weyl element.
