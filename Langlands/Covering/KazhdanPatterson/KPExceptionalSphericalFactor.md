# The finite-place spherical factor at an exceptional character

Over a nonarchimedean local field, let \(q\) be the residue cardinality and choose a uniformizer \(\pi\). For an exceptional character, the root power character \(\omega^n_{i,j}\) for \(i<j\) in *Metaplectic forms* (1984, §I.2, p. 62) takes the value \(q^{-(j-i)}\) at \(\pi\). This follows by expressing the positive coroot as the sum of its consecutive simple coroots and using the exceptional condition on each one.

With the ring of integers of Haar mass one, the spherical factor of that root is \((1-x^{j-i+1})/(1-x^{j-i})\), where \(x=q^{-1}\). The reversing permutation inverts every pair \(i<j\). For each \(j\), the differences \(j-i\) range over \(1,\ldots,j\), so the factors telescope to \(1+x+\cdots+x^j\). Each denominator is nonzero since \(q>1\).

`kpLocalExceptionalSphericalFactor` evaluates the product of the spherical rank-one factors of *Metaplectic forms* (1984, Proposition I.2.4). At a finite place of a number field, `kpFinitePlaceWhittakerCorrection` identifies the residue cardinality of the Hilbert completion with the absolute norm of the prime. The geometric product is then `kpWhittakerCorrection` for the singleton place, the local factor in Kazhdan and Patterson's *Corrections to “Metaplectic forms”* (1985, p. 419).
