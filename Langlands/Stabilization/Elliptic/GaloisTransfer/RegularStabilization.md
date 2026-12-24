# Regular elliptic stabilization

`GaloisTransfer.RegularStabilizationStatement` is the unstarred identity on strongly regular elliptic classes associated with Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §§9.2–9.6, pp. 392–396. The endoscopic sum uses `EndoscopicClasses`, so a class on $H$ must have strongly regular image in $G$. This condition matters even for the identity datum.

In §9.5, p. 393, the starred sums omit central elements of $G$ and of its quasi-split inner form. When $G$ is not a torus, strong regularity already excludes these elements. For a proper endoscopic torus $H$ one retains the elements with strongly regular image, even though they are central in $H$. When $G$ itself is a torus, the starred sums are empty. The statement here extends the identity to the full torus sums. Every element is then strongly regular, the preimage torus in the simply connected cover is trivial, and the character expansion has only the trivial character.

Fix the ambient Haar measures. For each centralizer torus $T$ choose a Haar measure, transport it to the adelic centralizers in the class, and write $v_T$ for the volume of $T(F)\backslash T(\mathbb A)^1$. Put $O_a^1=v_T O_a/\tau_1(T)$ as in [RegularOrbitalData](../RegularOrbitalData.md). This normalization cancels the effect of rescaling the torus measure. The sign for a torus centralizer is one.

`EndoscopicTest` gives the measures and an adelic test function for an endoscopic group. For a section $E$ as in [RegularCoefficient](RegularCoefficient.md), `TripleSection.Matches` requires (9.3.1), p. 393, on every `ComesFrom` relation between a class $w$ for a representative $i$ and a pair $p=(z,\kappa)$,

$$
\sum_{b\text{ above }w} O_b^1(f^{H_i})
=\sum_{a\text{ above }z}\mathrm{obs}(a)(\kappa)\,O_a^1(f).
$$

Both inner indices are adelic conjugacy classes. This equality is the entire transfer hypothesis. `TripleSection.stableTerm` sums the left side over $w$ and multiplies by $\tau_1(H_i)$. With `regularTerm` summing $v_T O_c(f)$ over stable classes and rational classes $c$ in them, the assertion is

$$
T_e^{\mathrm{reg}}(f)
=\sum_{i\in E}\iota(G,H_i)\,ST_e^{G\text{-reg}}(f^{H_i}).
$$

Here $\iota$ is `TripleSection.coefficient`, the value `ExtensionDatum.value` of the centre coordinates chosen at the representative, and the factor $\tau_1(H_i)$ of `stableTerm` is the $H$ factor of the same coordinates. By `ExtensionDatum.comparison` this value equals `Coefficient.kottwitzCoefficient` of the coefficient dictionary on the auxiliary extension, with the same two factors. The statement also asserts finite support on pairs $(i,w)$ of the stable orbital integrals and on $i$ of the stable terms. The passage from (9.6.5) to (9.6.6), p. 395, uses the multiplicity $|\mathrm{Out}(H_i,s_i,\eta_i)|$ of Lemma 9.7, pp. 396–397, which cancels the inverse multiplicity in $\iota$.

The explicit duality inputs are [GlobalTorusTateNakayamaStatement](../AdelicTorusDuality.md) and [TorusShaDualityStatement](../TorusShaDuality.md). The simply connected Hasse principle used for the obstruction is `Langlands.GroupScheme.NumberFieldHassePrincipleStatement`, proved by `Langlands.GroupScheme.numberFieldHassePrinciple`. For continuous compactly supported tests, [RegularOrbitalDataStatement](../RegularOrbitalData.md#sums-and-normalizations) states that the normalized orbital integrals agree with the ordinary ones under `RegularOrbitalData.Ono`.
