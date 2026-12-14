# Right translation of central tests

`KPTraceCentralTest.rightTranslate` retains the central data of a test and replaces its compact representative by
\[
  g\longmapsto\int_X a(x)f(gj(x)^{-1})\,d\eta(x).
\]
Here the family $j$ is continuous, $a$ is continuous with compact support, and $\eta$ is finite on compact sets. Inversion on the group converts this construction to `compactlySupportedLeftTranslateAverage` and preserves compact support.

These are derived identities for inserting a local operator on the input side of a fixed-centre trace test. For a fixed $g$, the left translates by $gj(x)g^{-1}$ agree with the desired right translates at every $zg$ for $z$ central. Thus `translate_full` and `translate_cut` from `KPFixedCentreCutTranslate` give `rightTranslate_full` and `rightTranslate_cut` under the same topological and measure assumptions.

For a strongly continuous representation $R$ on a complex Banach space, `rightTranslate_action` identifies the integrated cutoff action on $y$ with
\[
  \int_X a(x)\left(\int_G t.\mathrm{cut}(g) R(g)R(j(x))y\,dg\right)d\eta(x).
\]
The proof exchanges integrals on compact support. With $A$ the closed support of $a$ and $B$ that of the cutoff average, the joint support before translation lies in $A\times (B j(A))$. Right invariance of the Haar measure then allows the substitution $g\mapsto gj(x)$.
