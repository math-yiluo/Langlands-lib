# Isolating a regular transfer block by an ambient test

The choice of functions at the two separating places in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.7, printed pp. 1238–1239, involves prescribed values on
transfers of the same Levi constant term. The support restriction on
p. 1240 after (1) has a similar purpose. `BlockTest.Statement` treats
a finite place where the rows on one norm fibre form a
`LocalFamily.RegularBlock`.

The block has a common matching locus, as many chosen rows as rational
representatives, and permutations of the rows separating distinct
columns by ratios of transfer factors. Suppose its base row admits
a match strongly regular in the ambient space. Choose any open set
\(U\) containing the ambient images of the consistent representatives
and avoiding the exceptional parameters of `Twisted.exceptional`.
Invariance of \(U\) under conjugation is unnecessary.

For arbitrary complex values \(b_j\) on the chosen rows, a single
Schwartz–Bruhat test supported in \(U\) belongs to the allowed domain
and satisfies
\[
 \sum_{r\in R_j}
 \Delta_j(\delta_{1j},r)\,[M_r(F):M_r^0(F)]^{-1}
 I^{\tilde M}(\omega,r,f_{\tilde M})=b_j .
\]
This is the auxiliary convention of X.3.5, p. 1164.
`RegularBlock.matrix` includes the row factor `twistRoot`, so the
corresponding matrix target is `twistRoot` times \(b_j\).
Taking one value equal to one and the others zero isolates a row.

Simultaneously one may require zero on any finite list of other rows
whose representatives are ambient regular and whose ambient rational
orbits miss the chosen representatives. The same test works for every
additional Levi whose common regular orbits miss \(U\). Its constant
term on each such Levi is zero in the invariant quotient. This gives
the relative cuspidality required in X.7.2, p. 1228, when the region
misses those orbits for all Levis containing no conjugate of the given
Levi. The result presupposes the indicated block and open region.
It makes no assertion that an arbitrary collection of global
localizations lies in one such block.
