# Central characters in the action of cutoff tests

`KPTraceCentralTest.cut` uses a compact cutoff on the centre to enter a compact test in a trace formula. This module derives its effect on central eigenfunctions from `KPTraceCutoff` and the discrete quotient integration formula in `Langlands.Global.LeftCosetMeasure`. It concerns the fixed central character in the comparison of Flicker–Kazhdan, *Metaplectic correspondence* (1986), §§8 and 18.

Write $Z$ for the centre and $\Lambda=Z\cap\Gamma$. Let $F$ be continuous with values in a complex Banach space, with $F(zg)=\chi(z) F(g)$. For a second countable locally compact Hausdorff group with Haar measure, `integral_cut_smul` proves

$$
\int_G t.\mathrm{cut}(g) F(g)\,dg
 = \left(\int_Z w(z)\omega(z)\chi(z)^{-1}\,d\mu(z)\right)
   \int_G f(g) F(g)\,dg .
$$

The parenthesis defines `cutScalar`. The double integral is absolutely integrable since its support is contained in the compact set given by $z\in\operatorname{tsupp}w$ and $g\in(\operatorname{tsupp} w)^{-1}\operatorname{tsupp} f$. Exchange the integrals and translate by $z$ in the group variable. The eigenfunction law supplies the inverse character.

Suppose $\Lambda$ is discrete. For continuous $\chi$ trivial on $\Lambda$, `cutScalar_eq_zero` gives zero if $\chi\ne\omega$. Indeed, integrating a continuous $\Lambda$-invariant function against a cutoff is independent of the cutoff. Apply `kpTraceCutoff.sum_integral` to each cutoff times the function, using the other cutoff as weight. Inverting the summation index and translating identifies the terms. Translating one cutoff now multiplies the character integral by a character value, which can be chosen different from one.

For $\chi=\omega$, `cutScalar_self` gives the integral of $w$. By `kpTraceCutoff.volume` this is the real volume of $\Lambda\backslash Z$ for the discrete quotient measure induced by $\mu$, since the periodization of $w$ is one. `volume_pos` gives strict positivity when $\mu$ is nonzero and locally finite. The image of the compact support covers the quotient, so its locally finite quotient measure is finite there.
