# Independence of stable unramified descent

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.1, p. 1181, define the stable character by (2) for a quasi-split underlying
group, an inner twist and the trivial character. They explain that independence
of the decomposition will follow from the comparison with the ordinary
character. `StableDecompositionStatement` gives a direct form of this
independence using the stable coefficients.

## Common translate

Use the centre and support data of `UnramifiedSystem` with `FullPairs` and
`Compatible` as in `Decomposition` and `Unramified`. Each list of contributing
pairs is finite. Fix $y\in T$ whose class $[y]_L\in T/A_L$ occurs at every
Levi $L$. In the principal case take $y=1$, with the principal data in the
supports. The hypothesis on $y$ is explicit. There is no assertion that an
arbitrary class in the support at one Levi occurs throughout the system.

Write $D_L=D_{L,[y]_L}$ for the full fixed centre `centreAt`. On contributing
pairs the coefficient `stableFactorAt` and the product `stableProductAt` are

$$
 e_L(P,Q)=\frac{d_{\tilde M}^L(P,Q)}{[D_P\cap D_Q:D_L]},\qquad
 (f*_y g)(L)=\sum_{(P,Q)\in\mathrm{pairs}(L)}e_L(P,Q)f(P)g(Q).
$$

The relative index in Lean takes the value zero for infinite index, with
division by zero defined as zero. The identities also hold with that convention.

## Conclusions

For contributing pairs $(P,K)$ at $L$ and $(I,J)$ at $P$ the full centres obey

$$
 [D_P\cap D_K:D_L]\,[D_I\cap D_J:D_P]=[D_I\cap D_J\cap D_K:D_L].
$$

The product $*_y$ is commutative and associative. Consequently, for any
single-weight input values, two binary decompositions with the same multiset
of leaves give the same `stable` value at $[y]_L$ for each $L$. This statement
compares individual values without any assumption of equality after summing
over endoscopic data. For a finite nonempty set of weights each leaf occurs
once. The assertion is pointwise in the spectral parameters.
