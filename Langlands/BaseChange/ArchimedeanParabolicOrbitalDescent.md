# Ordinary parabolic orbital descent over the reals and complexes

Ordinary parabolic descent gives the split archimedean comparison in the
construction of matching functions in Henniart and Herb, *Automorphic
Induction for GL(n) (over Local Nonarchimedean Fields)*, §7.7. Let \(G\) be
the general linear group, \(M\) a standard block Levi, \(U\) the upper
radical, and \(K\) the orthogonal or unitary compact subgroup.

`ArchimedeanParabolicOrbitalDescentStatement` expresses the existence of a
map \(T\) on continuous compactly supported tests over a finite-dimensional
normed field extension \(F/\mathbb R\). For \(d\in M\) regular semisimple in
\(G\), it satisfies
\[
O_M(d,Tf)
= |N_{F/\mathbb R}(D_{G/M}(d))|^{1/2}\, O_G(d,f).
\]
The two quotient measures are compatible with the specified ambient Haar
measures and centralizer Haar measures. The pushforwards of the centralizer
measures into \(G\) must agree under the Levi embedding. The absolute value
of the norm to \(\mathbb R\) is the usual absolute value over \(\mathbb R\)
and the square of the complex norm over \(\mathbb C\).

The centralizer of \(d\) lies in \(M\). The ambient product formula in Levi,
radical, and compact coordinates descends to the compatible quotient
measures with its positive scalar \(c\). In those coordinates the radical
displacement on product Haar measure has multiplier
\(|N_{F/\mathbb R}(D_{G/M}(d))|^{-1/2}\delta_P(m)^{1/2}\) at a Levi
conjugate \(m\) of \(d\). This follows from
`map_parabolicRadicalDisplacement_archimedean`, Haar uniqueness, and
conjugation invariance of the relative discriminant. The orbital integral
formula for `continuousParabolicConstantTerm` then gives the identity with
\[
(Tf)(m)=c\,\delta_P(m)^{1/2}
        \int_{U\times K} f(k^{-1} m u k)\,d(u,k).
\]
The continuity and compact support come from the continuous constant term.
`realArchimedeanParabolicOrbitalDescent` and
`complexArchimedeanParabolicOrbitalDescent` obtain the ambient product
formula from `realParabolicHaar` and `complexParabolicHaar`, respectively.
