# Replacing a single factor of a product test

This gives a spectral use of the product tests in `KPFixedCentreTestProduct`, in the setting of Flicker–Kazhdan, *Metaplectic correspondence* (1986), §§8 and 18. It derives a local operator identity from `KPFixedCentreCutTranslate` and `KPFixedCentreCutCoefficient`.

Let $p$ map a restricted product of groups $G_i$ with subgroups $K_i$ continuously and surjectively to a group $H$. Write $j_i$ for `kpTestInsertion`, the map from one factor to $H$ obtained by inserting identities elsewhere and applying $p$. Its continuity follows from the inclusion of the product with the coordinates outside $i$ restricted to $K_k$.

`HasKPTestProduct` expresses the equality $F(p(g))=\prod_{k\in S} f_k(g_k)$ for all sufficiently large finite $S$ whenever $g$ lies in the prescribed subgroups off $S$. This holds for a descent of a restricted test by `of_restricted`. The factors determine $F$ by surjectivity and the fact that every tuple has only finitely many exceptional coordinates.

Let $t,s$ be two central tests with the same central Haar measure and character. Suppose their full averages have product formulas with factors $f,f'$ equal off $i$, and for a continuous compactly supported weight $a$ and s-finite measure $\eta$ finite on compact sets suppose

$$
f'_i(y)=\int_{G_i} a(x) f_i(x^{-1}y)\,d\eta(x).
$$

`translate` proves the product formula with factors $f'$ for the full average of the translated test built from $t$. It chooses $S$ containing $i$, separates the factor at $i$, and takes the remaining product outside the integral. No factor is divided out.

For a second countable locally compact Hausdorff group $H$ with two-sided Haar measure and a second countable Hausdorff local factor, `action` applies this result to a Hilbert space representation by bounded operators with continuous orbit maps. Assume the intersection of the centre with the distinguished subgroup is discrete and acts trivially. Writing $T_t,T_s$ for the integrated cutoff actions, the identity on every vector is

$$
 T_s v=\int_{G_i}a(x)R(j_i(x))T_t v\,d\eta(x).
$$

Indeed, the translated test and $s$ have the same full central average. Equality of cutoff actions then allows the use of `translate_action`, independently of the chosen compact representatives and cutoffs.
