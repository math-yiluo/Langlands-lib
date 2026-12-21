# Interpolation of essential lifted characters

`LocalTraceInterpolationStatement` isolates a local input to the supplementary comparison. Arthur, *The Endoscopic Classification of Representations*, §3.5, pp. 154–156, (3.5.3), and pp. 163–164, Corollary 3.5.3, uses characters indexed up to the outer action. See also Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, v5, §4.3, pp. 99–100, Proposition 4.3.9. The statement here is a derived finite interpolation criterion at a totally disconnected place.

In an `EssentialBlock` the finite group $E$ has central subgroup $Z$ and prescribed character $\chi$ on $Z$. The selected elements are essential and distinct modulo conjugation and central translation. For any complex values $c_r$ on them, the first assertion gives coefficients $d_a$ on irreducible labels of central character $\chi$ with
$$
  c_r=\sum_a \operatorname{tr}_a(r^{-1})d_a.
$$
The inverse is appropriate to a dual multiplicity space, consistent with the inverse central character of `LiftedTrace.R`.

A `LocalTraceFamily` assigns pairwise inequivalent irreducible admissible smooth representations of the local group $H$ to all labels across its finitely many blocks. The function `raw` replaces $d_a$ in this formula by the character distribution of the corresponding constituent evaluated on a Schwartz–Bruhat test. The finite nonempty list of automorphisms indexed by $\Omega$ gives the average $|\Omega|^{-1}\sum_\omega f(\omega x)$. For each index $i$ the rows used in its average must all map to $i$ under `orbit`. This allows repeated rows and, in particular, stabilizers in a finite outer action. No group law on the list of automorphisms is needed.

`Realizes` requires every such average to belong to the specified test subspace $Q$ and its actual lifted trace at $i$ to equal the normalized average of the corresponding raw expansions. Under these hypotheses the second assertion gives a single test in $Q$ attaining any prescribed values on the indices. Taking the indices to be a finite set of classes and prescribing an indicator gives the local test in `SupplementaryTracesStatement`. Identifying the constituent decomposition and verifying its compatibility with averaging for a particular family remain hypotheses.
