# Smoothness and properness of the fixed locus

`Langlands.AlgebraicGeometry.tameFixedLocus` proves `TameFixedLocusStatement`.
Let \(Y\to S\) be smooth and proper and let \(\sigma\) be an automorphism over
\(S\) with \(\sigma^n=1\) for a positive integer \(n\) invertible in
\(\Gamma(S,\mathcal O_S)\). Write \(j:E\to Y\) for the equalizer of \(\sigma\)
and the identity over \(S\), and \(q:E\to S\) for its structure map.

## Local finite presentation

The inclusion \(j\) is a pullback of the diagonal of \(Y\to S\).
The composite of this diagonal with the first projection is the identity,
and the projection is locally of finite type by base change. Thus
`locallyOfFinitePresentation_of_comp` gives local finite presentation of
the diagonal. Base change along the pair \((\sigma,1)\) and composition
with the smooth map \(Y\to S\) give local finite presentation of \(q\).

## Lifting fixed points

The proof uses the square-zero averaging argument of
`HenselianFiniteFixedPointLifting` on affine opens. At \(x\in E\), take
an affine neighbourhood \(S_0=\operatorname{Spec}R\) of \(q(x)\) and
affine neighbourhoods \(U\subseteq V\) of \(j(x)\) over \(S_0\) such that
\(\sigma(U)\subseteq V\). This is possible since \(\sigma\) fixes \(j(x)\).
Choose an affine neighbourhood \(W\) of \(x\) in \(j^{-1}(U)\).

Take an \(R\)-algebra \(B\), an ideal \(I\) with \(I^2=0\), and a
\(B/I\)-point of \(W\). Its image in \(U\) lifts to a \(B\)-point by
smoothness of \(Y\to S\). Every translate of this lift by \(\sigma^i\)
has the same reduction. Since the quotient map induces a surjection on
spectra, all these translates still land in \(U\). The lemma `liftInChart`
expresses this fact using the point correspondence of `AffineChartPoints`.

Let \(g_i:\mathcal O(U)\to B\) be the corresponding algebra maps. In
`average` the function
\[
 k(a)=n^{-1}\sum_{i=0}^{n-1}g_i(a)
\]
reduces to their common reduction, since the unit \(n\) restricts to a
unit in \(R\) and hence in \(B\). To prove multiplicativity, take any
\(a',b'\) reducing to the images of \(a,b\). Expanding
\((a'-g_0(a))(b'-g_0(b))=0\) gives
\[
 a'b'=a'g_0(b)+g_0(a)b'-g_0(a)g_0(b).
\]
Averaging this identity for \(a'=g_i(a), b'=g_i(b)\) and applying it
again for \(a'=k(a), b'=k(b)\) gives \(k(ab)=k(a)k(b)\).

The lemma `fixedLift` compares points in \(V\). Let \(\beta,\gamma\)
be the maps \(\mathcal O(V)\to\mathcal O(U)\) induced by \(\sigma\) and
the inclusion. Then \(g_i\beta=g_{i+1}\gamma\), and \(g_n=g_0\) by
\(\sigma^n=1\). Summing the differences telescopes, giving
\(k\beta=k\gamma\). Hence the averaged point is fixed as a morphism
and factors through \(E\). Its reduction is the original point by
monicity of \(j\), so `liftInChart` places this lift in \(W\).
This proves formal smoothness of \(\mathcal O(W)\) over \(R\) by the
square-zero lifting criterion. With finite presentation it gives
smoothness on each such chart, hence smoothness of \(q\).

## Image and geometric points

Separatedness of \(Y\to S\) makes \(j\) a closed immersion, so \(q\) is
proper. Its image is closed by properness and open by smoothness.
For a geometric point \(s:\operatorname{Spec}\Omega\to S\) in this image,
`LangWeil.SpaceFamily.exists_lift_of_mem_range` applies to the locally
finite type morphism \(q\) and gives a lift over the same algebraically
closed field \(\Omega\). Composing with \(j\) gives a fixed lift to \(Y\).
Conversely a fixed lift to \(Y\) factors through the equalizer over \(S\),
so the range of \(s\) lies in the image of \(q\).
