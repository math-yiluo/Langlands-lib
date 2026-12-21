# Averaging over compact choices under a covering

`CoveringCharacterAverageStatement` isolates the character projection in Mœglin–Waldspurger (MW), *Stabilisation de la formule des traces tordue*, vol. 2, VII.4.6(3), pp. 810–811, and the ensuing subtraction of the proper endoscopic terms.

## The groups and the characters

The ambient group in Lean is the group of adelic points. The subgroups in the factorization $G=RVHK$ have the following meanings, with $V_0\subset S$ the two finite sets of places.

| Lean | Group in VII.4.6 |
| --- | --- |
| `R` | $G(F)$ |
| `V` | $G(F_{V_0})$ |
| `H` | $G(F_{S\setminus V_0})$ |
| `K` | $K^S$ |
| `N` | $q_\flat(G_\flat(F_{S\setminus V_0}))\subset H$ |

MW take $S$ large enough for this factorization. Inversion identifies the finite set of right cosets $N\backslash H$ with the left cosets $H/N$. The map `r` sends a left coset to a representative of the corresponding right coset. Normality of $N$ is unnecessary.

The finite set `D` indexes the proper endoscopic terms on the covering side. For each $d$ take the character $\omega_d$ obtained by pulling $\omega_\star$ back to the adelic points of $G$. Its triviality on $R$, $K$ and $N$ enters explicitly. These are the rational points, the unramified compacts outside $S$, and the subgroup by which the averaging set is quotiented. By VII.4.5(2), p. 807, the test $\omega_d=1$ selects the data coming from $G$.

## Projection and subtraction

Write $f$ for the invariant vector $f_\star$ in a representation $\pi$ of `V`. For each $d$ the linear map $T_{d,h}$ models transfer for compacts conjugated by $h\in H$. The two transformation laws used in the proof are imposed on these maps. The action on the input is written in the convention $T_{d,h}(\pi(v)t)=\omega_d(v)T_{d,h}(t)$. The change of compact gives $T_{d,h}(t)=\omega_d(h)^{-1}T_{d,1}(t)$. The linear form $L_d$ models evaluation against the stable unipotent distribution, independent of the compacts.

Put $C_d(h)=L_d(T_{d,h}f)$ and $m=|H/N|$. The first conclusion gives the projection

$$
\frac{1}{m}\sum_{x\in H/N}C_d(r(x))=
\begin{cases}
C_d(1)&\omega_d=1,\\
0&\omega_d\ne 1.
\end{cases}
$$

For arbitrary weights $i_d$, suppose the difference $B(h)-\sum_d i_d C_d(h)$ has constant value $b$. Then

$$
\frac{1}{m}\sum_{x\in H/N} B(r(x))-\sum_{d\,:\,\omega_d=1} i_d C_d(1)=b.
$$

This is the step on p. 811 with $B$ the invariant unipotent term, $i_d$ the endoscopic coefficients and $b$ the stable term, after factoring out the common inverse modified Tamagawa number. The statement deals with the algebra of averaging. It assumes the transformation laws and the constancy of the stable difference for the second assertion. Constructing the transfer maps, proving the character criterion for endoscopic data and comparing the invariant distributions in VII.4.3 are separate issues.

Source identifier `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
