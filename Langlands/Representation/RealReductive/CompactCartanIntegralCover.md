# Cover data at a compact Cartan

`IsCompactCartanCover R S 𝔱 𝔰 p e` requires a finite central covering `p` from
`H` to `G`. The maximal compact of `S` is the preimage of that of `R`.
The real linear equivalence `e` from `𝔰` to `𝔱` must satisfy
`p(exp X) = exp(e X)` for every `X` in `𝔰`. Compactness and the Cartan
condition are imposed separately in the construction and descent statements.

This internal definition isolates the group and exponential data in the descent
argument of Knapp (1986), Theorem 9.20, printed p. 311. Integrality enters
`CompactCartanIntegralCoverStatement` separately, so the same definition also
applies to covers used just for descent.
