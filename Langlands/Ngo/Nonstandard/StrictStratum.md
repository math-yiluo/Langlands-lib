# A strict local chart for the simple constituents of a support

This is a conditional reduction for the local argument in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.7.2–7.7.4. The tests here use **generic points of both ambient supports** in the setting of `GeometricCapFibers`. Ngô uses a point over a finite-field point on the smaller stratum and a generic point on the larger stratum after strict localization. This reduction does not supply the charts, the weight models, or the product lifts at ambient generic points.

## The chart condition

Fix a prime $\ell$, a scheme $X$ with Noetherian underlying space, a middle cut and a complex $C$. Let $Z$ be the larger support, of dimension $z$, and $x,y$ the smaller and larger points. For a map $i:V\to X$, `HasSimpleChart` asks for the following data.

* A strictly henselian local ring $R$ with topologically Noetherian spectrum $Y$, finite biproducts in the perverse heart on $Y$, and a map $g:Y\to X$ sending the closed point to $x$.
* A regular irreducible open $a:U\to Y$ with locally Noetherian scheme structure and compact Noetherian underlying space. Its generic point $w$ maps to $y$ under $g a$. Both residue extensions for $g$ are integral, and $g a$ factors through $i$. Write $d$ for the finite dimension of the closure of $a(w)$ **in $Y$**.
* For each simple perverse retract $T$ of any perverse cohomology of $C$ with closed support exactly $Z$, the normalized pullback $(g^*T)[-(z-d)]$ is isomorphic to a perverse object with no maps in either direction to perverse objects killed by derived restriction to $U$. The subtraction in the shift is integral.
* For each perverse object on $Y$ with this boundary property and with lisse cohomology on $U$, every residue-equivariant endomorphism at $a(w)$ in degree $-d$ lifts uniquely. This condition is an explicit hypothesis. It may require control of the branches of a local support.

The degree bound on $Y$ uses the dimension of the closure there. For example, at the generic point of a strictly henselian discrete valuation ring this dimension is one, even when $U$ is just the spectrum of the fraction field and has dimension zero. The test uses ordinary lissity on $U$ and imposes no perverse heart condition there.

For a structure map $\pi:X\to\operatorname{Spec}k$, `HasSimpleCharts` requires the test on every reduced irreducible closed model of $Z$ after restricting the model to any irreducible affine open smooth of specified constant relative dimension over $k$.

## Passage to the support columns

Take $C$ a retract of $A$ with split perverse degrees on $A$, a perverse sum for $C$ and length induction on the heart of $X$. If the pullback of $C$ to $V$ has lisse cohomology, `HasSimpleChart.strict` invokes `HasGenericColumns.of_stratum` with common shift $n=z-d$. It gives `HasStrictGenericColumns` for each indicated summand of the perverse degrees supported on $Z$.

Assume $k$ perfect, $\pi$ locally of finite type and quasi-compact, and $Z$ closed irreducible. `HasSimpleCharts.strict` takes the subscheme defined by the vanishing ideal of $Z$. Generic lissity of the pullback of $C$ gives one smooth affine stratum. Applying the test there suffices for all the summands.

`HasSimpleColumnTests` pairs this chart condition for each strict inclusion of meeting supports at their generic points with the weighted affine comparison of `HasWeightedGenericColumns`, still required for each larger-support summand, splitting and row coordinate. For a perfect finite or geometric field of characteristic different from $\ell$, with the same finiteness hypotheses on $\pi$ and an open immersion defining the meeting supports, `HasSimpleColumnTests.weighted` deduces `HasWeightedGenericColumns` assuming split perverse degrees on $A$, `VanishingSteps` on $C$ and `SupportCapRowsStatement`. The latter supplies a perverse sum. Finite length gives induction, and the meeting support lemma gives closedness and irreducibility. The weight comparisons pass through unchanged.
