# Recovering the expansion at the exceptional parameter

`DescentSelectedStatement` is a reduction for the auxiliary calculation in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.9.7, pp. 931–932. The implication for places uses VII.1.7 (3), p. 765,
which passes (nr1) and (nr2) to the child, and the definition of $S(x)$ in
VII.1.9, p. 767. The stable recursion, the endoscopic sum and the convention
for the principal term are in VII.1.10 (2)–(3) and its remark, p. 769.

For an inner parameter $y$ with chosen rational representative $\epsilon$,
put $m=|\Xi_\epsilon^{\Gamma_F}|$. On the elliptic, good-level locus the
distribution $B(y)$ printed in VII.3.2, p. 789, uses $m$ times the Tamagawa
ratio times stable unipotent descent. VII.3.3, p. 790, uses this distribution
in its expansion. The calculation in VII.5.8, pp. 828–830, instead uses
$m^{-1}$ as the component factor before the substitution in VII.5.9,
pp. 830–833. Accordingly `DescentReciprocal.value` is $m^{-2}B(y)$, and
`DescentReciprocal.expansion` uses this value in each child summand.
The assertion here concerns this reciprocal expansion. It gives no
identification with the expansion using the printed positive power.

Fix a presentation $R$, a maximal calculation $X$ and a diagram $A$ of its
remainder. Write $i$ and $x$ for the index and parameter in the auxiliary
occurrence of $X$. The hypothesis `Children` excludes the quasi-split inner
case for the parent. It requires goodness of $x$ and comparison of roots for
$A.P$. For each child $j$, it requires equality of the stable coefficient and
`DescentReciprocal.value` only at good parameters $y$ with norm $x$.
No comparison at $x$ itself is assumed.

1. Given `ParameterPlacesStatement`, these conditions imply equality of the
   endoscopic coefficient at $(i,x)$ and `DescentReciprocal.expansion` there.
2. Given `Inputs`, `Children` and `Data`, the same calculation satisfies
   `DescentMaximal.Calculation.Inputs`. In particular both total formulas
   hold whenever the remainder is strictly smaller. The endoscopic equality
   in part 1 supplies the hypothesis in the separation of the two sums.

`Inputs` collects the parameter, fibre sum, scalar, summand and separation
results. `Data` identifies the chamber systems and requires the diagram
counts and comparisons, a positive rank equal to the induction bound,
central and localization compatibility, stability of both unipotent inputs,
finite slices on both sides, trivial branch groups, separation, orbital
comparisons and the product identities for the fixed tests. This result
neither constructs these data nor establishes the stable child comparisons.
