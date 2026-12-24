# Finite interpolation of character integrals

The elliptic transfer image for SL₂ is described by inversion on the
norm-one torus in `RealImage` and `NonarchimedeanImage`. To express its
consequences for the one-dimensional representations in
`ComparisonCharacter`, we give the elementary compact group calculation
needed here. The application uses the torus of Kaletha, *Lectures on the
Stable Trace Formula with Emphasis on SL₂*, Example 3.37, and the dual
twists of *Covers of reductive groups and functoriality*, §4.7.

On a compact Hausdorff abelian group \(G\) with Haar measure \(dt\), put
\[
 I(g,\theta)=\int_G g(z)\theta(z)\,dt(z)
\]
for a continuous complex character \(\theta\). This is `characterIntegral`.
If the measure and \(g\) are invariant under inversion, a change of
variables gives \(I(g,\theta^{-1})=I(g,\theta)\). If translation by \(a\)
preserves \(g\), then \(\theta(a)=1\) whenever \(I(g,\theta)\ne0\).
In particular \(I(1,\theta)\) vanishes off the trivial character and
equals \(dt(G)\) there.

For a finitely supported function \(c\) of \(\theta\), `characterPolynomial`
is
\[
 P_c(z)=\sum_{\theta\in\operatorname{supp}(c)}
            \frac{c(\theta)}{dt(G)}\,\theta^{-1}(z).
\]
The preceding orthogonality calculation, applied to \(\theta^{-1}\psi\),
gives \(I(P_c,\psi)=c(\psi)\). Inverting the index shows that inversion
invariance of \(c\) implies the same for \(P_c\).

## Totally disconnected case

`exists_even_characterIntegral_iff` shows that the character integrals of
inversion-invariant Schwartz–Bruhat tests are exactly the finitely
supported inversion-invariant families, assuming inversion preserves the
measure. For necessity, `HomogeneousFunctions.Renard.exists_right_stabilizer_test`
gives an open stabilizer \(K\) of the test. Only characters trivial on \(K\)
can contribute. They factor through \(G/K\), a finite group with just
finitely many complex characters. For sufficiency, van Dantzig's theorem
and `RankinSelberg.isLocallyConstant_of_continuous_complex_character`
give local constancy of each character. Hence \(P_c\) is locally constant,
and compactness supplies compact support.
