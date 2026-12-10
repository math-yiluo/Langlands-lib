# Convolution identities for the lifted minimal compact action

For a finite central cover \(\widetilde G\to G\), let \(\widetilde K\) be the
inverse image of the maximal compact subgroup. For a finite Borel measure
\(\eta\) on \(\widetilde K\), a continuous complex weight \(\psi\), and a
continuous compactly supported test \(b\) on \(\widetilde G\),
`coverCompactAveragedTest` defines
\[
b_\psi(g)=\int_{\widetilde K}\psi(k)b(k^{-1}g)\,d\eta(k).
\]
Properness of the cover gives compactness of \(\widetilde K\).

Write \(I_\nu(b)\) for the action integrated against a left-invariant measure
finite on compacts on the lifted minimal compact picture with complex Banach
coefficients. The theorem `coverMinimalIntegratedAction_compactAverage` proves
\(I_\nu(b_\psi)=D_\psi I_\nu(b)\), where \(D_\psi\) is left convolution on the
compact picture. The compact subgroup acts by inverse left translation,
so its weighted orbit integral is the compact convolution. The theorem
`coverMinimalIntegratedAction_convolution` proves
\(I_\nu(a*b)=I_\nu(a)I_\nu(b)\) for compactly supported continuous tests.
Both identities use the integrated translate-average formula, with the
subgroup inclusion and the group identity map for the two averaging maps.

Bernstein and Krötz use the group convolution powers in *Smooth Fréchet
Globalizations of Harish-Chandra Modules*, §12.1.5, Lemma 12.6 (arXiv v3, p. 61).
The compact average is an instance of left convolution by a compactly supported
measure, defined immediately before (12.4) on p. 62.
