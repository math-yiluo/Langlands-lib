# Overlap of compact sets under conjugation

`Langlands.Analysis.exists_haar_conjugation_overlap_bound` estimates the Haar
measure of the slice `haarConjugationOverlap C a z`
\[
 S=\{u\in C: zua^{-1}\in C\}
\]
for a compact set \(C\) in a group with two-sided Haar measure \(\mu\).
Suppose conjugation by \(a\) induces an automorphism \(\sigma\) of a closed
subgroup embedded by \(j:N\to H\). Write \(\nu\) for left Haar measure on
\(N\) and assume \(\int f(\sigma n)\,d\nu(n)=r\int f\,d\nu\) for all real
functions, with \(r\ge 0\). Then \(\mu(S)\le Br\), with \(B\) independent of
\(a,z,\sigma,r\).

This estimate follows from Haar invariance and Fubini's theorem. For a compact
identity neighborhood \(D\) in \(N\), integrate the indicator of \(S\) at
\(u j(n)\) over \(D\times E\), where \(E=Cj(D)^{-1}\). For each \(n\in D\)
the integral in \(u\) is \(\mu(S)\) by right invariance. Conversely, fix \(u\)
and choose any \(n_0\) contributing to the slice if one exists. For every other
contributing \(n\), taking quotients of the two points in \(C\) gives
\(j((\sigma n_0)^{-1}\sigma n)\in C^{-1}C\). Thus the integral in \(n\) is at
most \(r\nu(j^{-1}(C^{-1}C))\) by scaling and left invariance. The preimage
is compact because the embedding is closed. Comparing the integrals and
dividing by \(\nu(D)>0\) gives the bound.
