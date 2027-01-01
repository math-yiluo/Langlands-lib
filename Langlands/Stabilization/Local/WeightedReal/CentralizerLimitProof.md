# The real height limit of the induced centralizer product

`LogGerms.centralizerLimit` proves [CentralizerLimitStatement](CentralizerLimit.md).
Let $L\le a$ be the two height spaces and write $\delta|_L$ for orthogonal
projection. The induced product has one factor for each centralizer root
positive on the chosen chamber of $L$. At a height $Y\in L$ regular for
all nonzero restrictions of the centralizer roots, both this product and
its value `familyZeroValue` converge to the corresponding expressions
formed directly on $L$.

This is the height limit in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1 (2016), II.1.7, pp. 202–203 (9)–(10),
with the centralizer coefficients and product of II.1.9, pp. 209–210 (3)
and the following display. It gives the continuous extension used in
V.6.2, p. 567 (3). The further identification of the projected coefficients
with those at an induced orbit representative, as in II.1.7 (11), is the
subject of [CentralizerDescent](CentralizerDescent.md).

## Removing inactive roots

`individual_product` expands `projectedRho` over the fibres of restriction.
Selection by `centralizerPositive` depends only on the restriction, so
each selected fibre includes every member of $T$ with that restriction.
Linearity of the parameter and the exponential sum identity split the
factor of a fibre into its individual factors.

Suppose $P$ is a chamber on $L$ and $Q$ is a chamber on $a$ whose
positive set contains $P$. For $\delta\in T$ with $\delta|_L\ne0$,
`ambient_choice` uses `RootsOnAmbientRays` to choose $\gamma\in R$ and
$m\in\mathbb Q_{>0}$ with $\delta|_a=m\gamma|_a$. Nested projection gives
$\delta|_L=m\gamma|_L$. Pairing with a chamber point shows that $\delta$
is selected exactly when $\gamma$ is positive (`positive_iff`). If
$\gamma\in Q$, it pairs nonnegatively with a point representing $P$.
Regularity of this point and $\gamma|_L\ne0$ give strict positivity.
Conversely $P\subseteq Q$. Thus `surviving_roots` obtains the selected
set on $L$ by removing exactly the roots vanishing on $L$ from the
selected set on $a$.

`induced_product` applies this result to the extension chosen by `inducedFamily`.
The extended parameter pairs with $\rho(\delta)|_a$ by evaluating $\Lambda$
on $\rho(\delta)|_L$. Since $\rho(\delta)=s_\delta\delta$, the removed
factors have exponent zero. Writing $B(t)=|e^t-e^{-t}|$, the factors of
`fineHeightProduct` are therefore

$$
\exp\!\left(\frac{i}{2}\Lambda(\rho(\delta)|_L)
  \log B(\langle\delta|_a,X\rangle)\right).
$$

This identity holds for every $X\in a$ with Lean's convention $\log 0=0$.

## The limit in each chamber

Write $z$ for the image of $Y$ in $a$. Orthogonal projection gives
$\langle\delta|_a,z\rangle=\langle\delta|_L,Y\rangle$ (`height_pair`).
At $z$ this identifies the product with `centralizerProduct` on $L$
(`at_height`). Each retained pairing is nonzero there by the hypothesis on
$Y$, so the corresponding logarithm is continuous (`active_log`). Taking
the finite product gives `continuous_product` for every fixed $\Lambda$.

## The limit of the value at spectral zero

`gather_roots` fixes the choices $\gamma_\delta,m_\delta$ independently
of $X$ and of the chamber. For each $\alpha\in L$ it forms the coefficient

$$
p_X(\alpha)=\sum_{\substack{\delta\in T,\ \delta|_L\ne0\\\gamma_\delta|_L=\alpha}}
 s_\delta m_\delta\log B(\langle\delta|_a,X\rangle).
$$

Each coefficient is continuous at $z$. Grouping the exponential factors by
$\gamma_\delta|_L$ gives `correctionFamily` with vector $p_X(\alpha)\alpha$
and constant base $\exp(1)$. Agreement on the chambers makes the sums `cM`
equal, so their `limUnder` values agree (`value_congr`). This also transfers
the chamber identity at $z$ to the two values at spectral zero.

Let $S$ be the set of distinct nonzero restrictions of $R$ to $L$, with
both signs, and put $n=\dim L-\dim(\mathrm{centralSpace}(R))$.
In `continuous_value`, [Expansions.rootExpansion](../Weighted/Expansions/RootExpansionProof.md)
gives the signed volume expansion associated with II.3.2, pp. 281–282,
between (4) and (5). In the half-parameter convention the value is

$$
\sum_{D\subseteq S,\ |D|=n}\mathrm{gramVolume}(D)
  \prod_{\alpha\in D}\frac{p_X(\alpha)}2.
$$

The sets and volumes are fixed. Taking the height limit in these finite
products and sums proves the conclusion without interchanging the height
and spectral limits.
