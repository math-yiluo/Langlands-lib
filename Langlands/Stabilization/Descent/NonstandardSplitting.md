# The kernel count for global nonstandard splitting

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.4.2, printed p. 678, and VII.9.1, VII.9.4, printed pp. 923,
926–928, especially (2) and (3), `moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

`NonstandardSplittingStatement` isolates the numerical argument for one
matched pair of tuples of local Levis. In VII.9.4 the finite nonempty set
$U$ of places lies outside $V$. Both lower corners of the diagram on
p. 928 use $U$, as in the horizontal arrow and (3), despite the $V$ printed
under the two products. The argument on finite products also makes sense
for empty $U$.

Use the [fixed dual centre coordinates](../../Endoscopy/Nonstandard/DualCenterCoefficient.md)
of `DualCenterData`. Write $C$ for `D.fixedCenter`, representing
$Z(\widehat M_i)^{\Gamma_F}$ in the two matched bases. The ambient dual
is adjoint. At $v$ use the datum `L v` for the simply connected covers
of the local derived Levis in VII.9.3–4. The corresponding coordinate
group $C_v$ represents the local quotient
$Z(\widehat M_{i,v})^{\Gamma_{F_v}}/Z(\widehat L_i^v)^{\Gamma_{F_v}}$.
A coordinate for each omitted orbit gives the ranks $a$ and $a_v$,
respectively $a_{M_2}$ and $a_{M_{2,v}}-a_{L_2^v}$ in the application.
With the common positive clearing integer $n$, the horizontal arrows
$J$ and $J_v$ are `N.jHat` and `(P v).jHat`. They go from side 2 to side 1
by raising the orbit coordinates to powers $nb$. Thus the coefficients are

$$
c=n^{-a}|\ker J|,\qquad c_v=n^{-a_v}|\ker J_v|.
$$

The vertical maps $q_i:C\to\prod_{v\in U} C_v$ are homomorphisms.
Assume $q_2$ is onto with finite kernel and that
$(\prod_v J_v)q_2=q_1J$. Write $k_i=|\ker q_i|$. The statement asks for
surjectivity and finite kernel of $q_1$, the equality $a=\sum_v a_v$, and

$$
k_2\prod_v c_v=c k_1,\qquad
\frac{d}{k_1}\prod_v c_v=c\frac{d}{k_2}\quad(d\in\mathbb R).
$$

The first identity uses rational coefficients. The second uses their real
images and the common measure ratio $d$ of p. 927, so that $e_i=d/k_i$
as in VI.4.2. For the terms where $d=0$, VI.4.2 sets both $e_i=0$
independently of the maps. Only the terms with nonzero $d$ need the
isogeny argument.

Counting the kernel of the composite along both paths gives (3) once
the exponents agree. Applying the same count to the squaring maps and
$q_2$ on both sides gives the rank equality directly. This formulation
separates the calculation from the construction of the vertical maps,
their identification with the dual maps of the Levi tuple, the equality
of the measure ratios and the comparison of stable distributions. This
module states the calculation without proving it.
