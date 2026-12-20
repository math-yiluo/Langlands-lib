# The support and mass of a triple convolution of compact types

`Langlands.Endoscopy.Generic.compactStability` proves
`CompactStabilityStatement`. This is the compact subgroup calculation of
Varma, *On a result of Mœglin and Waldspurger in residual characteristic 2*,
Lemma 9(a) (stated on PDF p. 15 and proved on PDF p. 20 from the
bi-equivariance (28)), in the regular case recalled on PDF p. 14, where the
only double coset is the trivial one. Varma's tests equal the inverse
character on the subgroup, without the volume factor, so his scalar
\(\operatorname{meas}(G'_n\cap G'_{n+1})\operatorname{meas}(G'_n)\) becomes
\(\mu(K_n\cap K_{n+1})/\mu(K_{n+1})\) once each test is divided by the volume
of its subgroup. The restriction on intertwining in the growing subgroup,
which Varma derives from his Lemma 5(d), is a hypothesis here, and no
normality of the subgroups is assumed.

Write \(K,D\) for the compact open subgroups at levels \(n,n+1\) and
\(f_K,f_D\) for the inverse character tests of mass normalization
\(\mu(K)^{-1},\mu(D)^{-1}\). Factor \(x\in K\cap D\) as \(up\) inside
\(K\). Nesting gives \(u\in D\), so \(p=u^{-1}x\) is in \(D\) too.
The two characters therefore agree at \(x\), with value \(\chi(u)\).

Left and right translation by \(K\) multiply
\(T=f_K*(f_D*f_K)\) by the corresponding inverse character values; this
uses the translation laws `Langlands.Hecke.TestFunction.convolution_leftTranslate` and
`Langlands.Hecke.TestFunction.convolution_rightTranslate` of the module
`Langlands.Representation.Hecke.Corner`. Consequently, if \(T(x)\ne0\) then
comparing \(T(kx)=T(xl)\) whenever \(kx=xl\) proves that \(x\) intertwines
the character of \(K\). The support bound
`Langlands.Hecke.TestFunction.support_convolutionIntegral_subset` for convolution
gives \(x=y d w\) with \(y,w\in K\) and \(d\in D\). Factor \(d=up\) inside
\(D\). Nesting gives \(pw\in K\), so the same translation laws imply
\(T(u)\ne0\). The intertwining hypothesis now puts \(u\) in \(K\) and hence
\(x\in K\).

At the identity, right equivariance of \(f_D*f_K\) cancels the character
in the outer integral, giving \(T(1)=(f_D*f_K)(1)\). In this last integral
the two characters cancel on \(K\cap D\) by their agreement. Thus
\[
T(1)=\frac{\mu(K\cap D)}{\mu(D)} f_K(1).
\]
Left equivariance and the support bound give the asserted equality of tests
everywhere. Both volumes are nonzero because the subgroups are compact and
open (`Langlands.Hecke.HeckeAlgebra.compactOpen_complex_mass_ne_zero`), so the scalar
is nonzero, as `CompactType.Stable` requires.

Beyond a single threshold all the decompositions, nesting conditions and
intertwining restrictions hold. For \(n\le m\le l\), factor a level \(m\)
element inside its own subgroup. Its \(U\) factor lies at level \(l\), and
its \(P\) factor at level \(n\), with the required product of character
values. This and the convolution identity give `CompactType.Stable`.
Exhaustion on \(U\) and contraction on \(P\) give the two clauses of
`CompactType.Approximates`.
