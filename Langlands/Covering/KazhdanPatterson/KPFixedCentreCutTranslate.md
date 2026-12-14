# Inserting local operators into central tests

`KPTraceCentralTest.translate` adapts `Langlands.Analysis.compactlySupportedLeftTranslateAverage` to the tests for the comparison of Flicker–Kazhdan, *Metaplectic correspondence* (1986), §§8 and 18. It changes the compact representative and keeps all central data fixed. For a continuous map $j:X\to G$ and a continuous compactly supported weight $a$ on $X$, it replaces $f$ by

$$
  g\longmapsto\int_X a(x)f(j(x)^{-1}g)\,d\eta(x).
$$

Here the group is second countable locally compact Hausdorff, $X$ is second countable Hausdorff, and $\eta$ is s-finite and finite on compact sets. The local application takes $j$ to be insertion of one place.

`translate_full` and `translate_cut` show that the same replacement acts on the full and cutoff averages. For fixed $g$, the double integral involves only $x$ in the support of $a$ and central $z$ in the compact set $j(\operatorname{tsupp} a)\operatorname{tsupp}(f)g^{-1}\cap Z$. The proof exchanges the integrals and commutes $z$ with $j(x)$. It applies to both central weights, including the one without a cutoff.

For a representation by bounded operators on a complex Banach space with continuous orbits, `translate_action` computes the action of the new cutoff test on a vector. It is the integral against $a(x)$ of the action of $j(x)$ on the result of the original cutoff operator. This follows by applying `integral_compactlySupportedLeftTranslateAverage_smul` to the continuous compactly supported cutoff test.
