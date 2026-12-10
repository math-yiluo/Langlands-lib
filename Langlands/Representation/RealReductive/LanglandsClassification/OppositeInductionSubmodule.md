# Irreducible submodules of opposite induction

## Statement

Let \((P,\sigma,\nu)\) be Langlands data of an inner-type real reductive
group. If an irreducible Harish-Chandra module \(Y\) embeds in the
Harish-Chandra module of the normalized induction from \(\bar P\) at
\(\nu\), then \(Y\) is a Langlands quotient for \((P,\sigma,\nu)\).
`OppositeInductionSubmoduleStatement` assumes basic induction, smooth
comparison, the scalar opposite intertwining statement, and the normalized
coefficient limit.

## Proof

For each positive root of \(\bar P\), its negative is positive for \(P\).
Negating a trace dual vector gives a trace dual for the negated root, so
\((\bar P,\sigma,-\bar\nu)\) is also Langlands data. The largest proper kernel
result gives a largest proper submodule of the \(-\bar\nu\) induction from
\(\bar P\). The invariant compact Hermitian pairing and the annihilator
argument give a smallest nonzero submodule of the \(\nu\) induction from
\(\bar P\).

That smallest submodule is contained in both the image of \(Y\) and the image
of the opposite intertwiner \(j\) from \(P\). The inverse image of
\(\operatorname{im}Y\) under \(j\) contains a vector outside its kernel, so
largest properness implies that it is the entire source of \(j\).
Irreducibility of \(Y\) and the same nonzero intersection give
\(\operatorname{im}Y\subseteq\operatorname{im}j\). The two images agree.
Inverting the embedding on this image gives the surjective intertwiner
from the original induction to \(Y\).

## Source

Borel and Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition, Chapter IV,
Corollaries 4.6 and 4.7, printed p. 85. The proof uses the invariant compact
pairing and the closed-subspace annihilator argument to obtain the smallest
submodule.
