# Non-elliptic vanishing for the Harris group

Module `Langlands.Shimura.PEL.HarrisNonEllipticVanishing`.

`Langlands.Shimura.KottwitzReal.harrisStableOrbitalNonEllipticVanishing`
proves `HarrisStableOrbitalNonEllipticVanishingStatement`. For every
central character, Haar measure on the norm-one group and test function
as in the statement, vanishing of the stable orbital integral for all
choices of measures at regular non-elliptic points implies vanishing for
all choices at semisimple non-elliptic points.

For a semisimple non-elliptic point \(\gamma\), choose the deformation
\(\gamma_s\) in `HarrisNonEllipticDeformation` and let \(T\) be the common
slice centralizer at the sufficiently small positive parameters. The
regular points along this deformation are non-elliptic and each has a
single real conjugacy class in its stable class.
`orbitalIntegral_eq_zero_of_isRegularSemisimple` therefore gives
ordinary orbital vanishing there. The deformation preserves the
multiplier, so the orbital test \(\phi\) is the same at every parameter.

Fix a continuous nonnegative quotient normalizing function \(\rho\)
for \(T\) and the centralizer Haar measure of a regular member. The
proof uses the integrals

\[
J(s)=\int_{G_1}\rho(g)\,\phi\bigl(g^{-1}\operatorname{normalized}(\gamma_s)g\bigr)\,d\mu(g).
\]

For either a regular parameter or \(s=0\), let \(H\) be the slice
centralizer at that parameter. The left quotient for \(T\) in \(H\)
is compact. At regular parameters \(T=H\), and at zero this follows
from the compact cover of the split-element centralizer in
`HarrisNonEllipticCompactness`. Integration against \(\rho\) descends
to the \(T\)-quotient. Quotient integration in stages then expresses
\(J(s)\) as the ordinary orbital integral times the mass of the
intermediate quotient. The mass is finite by compactness and positive
by the nonzero compatible quotient measure. Thus \(J(s)=0\) at the
regular parameters under consideration.

The uniform compactness estimate for conjugators with normalized
conjugate in the support of \(\phi\) bounds them modulo \(T\) near
zero. The support property of \(\rho\) cuts this set down to a fixed
compact set in \(G_1\) wherever the integrand is nonzero. The product
of bounds for \(\rho\) and \(|\phi|\) on the respective compact sets,
times the indicator of the resulting compact set in \(G_1\), is
integrable. Pointwise continuity and dominated convergence give
\(J(0)=0\). The positive quotient mass then gives ordinary vanishing
for the supplied orbital measures at \(\gamma\). Finally, every
representative contributing to the stable sum is semisimple and
non-elliptic, so its signed term is zero.

The proposition isolates the non-elliptic vanishing needed in the
passage from regular to semisimple points in R. E. Kottwitz,
*On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), Lemma 3.1 and its proof, printed
p. 659 (PDF p. 7), `kottwitz-1992-lambda-adic-simple-shimura`. The
argument here uses the Harris signatures, the matrix deformation and
compactness estimates above, and the quotient integral formula in
`Langlands.Analysis.Local.QuotientHaarInStages`.
[Original article](https://doi.org/10.1007/BF02100620)
