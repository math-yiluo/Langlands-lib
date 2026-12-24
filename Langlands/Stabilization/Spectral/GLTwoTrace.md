# The exchange trace for rational GL₂

`GLTwoTraceStatement` specializes the proper part of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1206,
to $GL_2$ over $\mathbb Q$. It treats ordinary translation for every choice
of the one-dimensional height coordinate and the pinned inverse-transpose
twist. The two cases use the same measured Borel data.

In `GLTwoTraceFormula` the rational Levi image is the diagonal subgroup.
There is exactly one proper regular pair, represented by the exchange matrix.
Its proper coefficient is $1/4$. The inducing Levi is a torus with compact
canonical quotient. It has `CanonicalDiscreteTraceClass`, and the induced
source action has a `CountedDiscreteSpectrum`.

For every `CompactTest` and each member $s$ of a `DistinctLabels` family,
write $Z_j(p)$ for the exchange compression at frequency $p$ and label $j$,
using the terms assembled at $s$. These have trace norm majorants and
absolutely integrable traces with summable integrals of their absolute values
across labels. On the zero fibre the normalized test is $cf$, with $c=1$ in
the ordinary case and $c=1/2$ in the pinned case. The compression $X$ of its
twisted induced operator at $s$ is trace class and

$$
\int \operatorname{tr} Z_s(p)\,dp=\operatorname{tr} X,\qquad
\int \mathrm{mwSum}(p)\,dp=\tfrac14\operatorname{tr} X.
$$

The transfers and returns satisfy their defining properties, and the second
integral is absolutely convergent for any maps satisfying those properties.
The factor from the split centre occurs only in $c$.

The additional conclusion `ProperFamily.Separates` assumes
`CanonicalDiscreteTraceClass` on $GL_2$ itself. It gives the full selected
separation for restricted tests and the absolute fixed-radius sum under the
level conditions of `CanonicalSeparation`. The exchange estimates and both
integral identities above are independent of this additional hypothesis.
