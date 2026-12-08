# Terms in the Harris Kottwitz point count

Kottwitz's formula (5.1), *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), pp. 661–662, uses an ordinary
orbital integral away from \(p\), a twisted orbital integral at \(p\), and the
volume of the compact inner form of the real centralizer modulo the split centre.

For \(K^p=\texttt{inverseOpposite}\,U\), `awayHeckeCombinationTest`
evaluates `levelHeckeCombination` and embeds the resulting values of the
coefficient field in \(\mathbf C\). By `awayHeckeCombinationTest_apply`,
the weight at an ordinary representative \(g\) multiplies the
characteristic function of \(K^p g K^p\). The transporter in the frame
group is \(\operatorname{op}(g^{-1})\), since a frame translation with
ordinary transporter \(t\) has test \(1_{K^p t^{-1}K^p}\) in Kottwitz,
*Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc.
5 (1992), §16, printed pp. 429–434.
The finite centralizer signs use the split ranks of a centralizer and its
quasi-split inner form. The real sign is `KottwitzReal.compactFormSign`.

The away centralizers are the point centralizers of the local components
of \(\gamma\). At \(p\) the centralizer is the descended group of
\(\delta\) for the arithmetic Frobenius twist of the test datum. The
ordinary and twisted orbital integrals use quotient measures for the
ambient Haar measures giving \(K^p\) and the extension hyperspecial
subgroup volume one, respectively. The reference tangent basis for
the twisted measure is that of the \(p\)-component of the rational
centralizer of \(\gamma_0\); `AssociatedTwistedHaar` transports its
density through the stable conjugacy of the norm. These are the measures
of Kottwitz, *Shimura varieties and λ-adic representations*, in
*Automorphic Forms, Shimura Varieties, and L-functions*, Part I (1990),
§3, printed pp. 171–173.

`TripleOrbitalData.UsesTamagawaMeasures` multiplies each local trace
density by the local Artin factor of the rational reference centralizer.
It divides the finite product by the leading coefficient of the
character \(L\)-function. The away cylinder product and the transported
\(p\)-adic density are allowed positive scalings \(s^p,s_p\),
respectively. The real quotient density divides by \(s^p s_p\),
so the product of the three measures has Tamagawa normalization. The
quotient uses the character measure of the positive split centre, given
by \(d\log|\nu|\) for the rational multiplier \(\nu\). This is
Kottwitz's normalization in *Shimura varieties and λ-adic
representations*, §4, printed pp. 173–174.
