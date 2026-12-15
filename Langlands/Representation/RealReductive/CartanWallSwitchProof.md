# Changing the positive root in the rank-one quotient

`Langlands.RealReductive.cartanWallSwitch` proves `CartanWallSwitchStatement`. Let $N$ be the strictly positive space for the wall functional $d$. Both $E$ and $F$ have wall weight zero, so their brackets preserve $N$. Each exponential in the multiplier preserves brackets by `exp_mul_ad`. By `positiveAdjointExp`, using the grading on the side where its generator is positive, it preserves $N$ and has principal minor one there. These properties pass to products by `coordinateMinor_rules`.

Write $x(t)=\exp(t\operatorname{ad} E)$. By `cartanWallFactor`, $T$ acts on the complex Cartan as $x(s)$ modulo $N$. Thus $S=x(-s)T$ fixes the Cartan modulo $N$. The triangularity test `cartanTriangularity` applied with the wall grading shows that $S$ preserves $N$, and its graded map preserves root spaces and fixes $H$. By multiplicity one, that map acts by scalars $a,b$ on $E,F$. The weight-zero projection of $[SE,SF]=SH$ gives $ab=1$. Multiplying back by $x(s)$ shows that $T$ preserves $N$ and

$$TE\equiv aE,\qquad TF\equiv b x(s)F\pmod N.$$

Here $a=z$ by taking coordinate $i$. For a positive vector $X$ on the original side, $X-[X]_iE$ lies in $N$. Bracketing that difference with $H$ and applying $T$ still gives a vector in $N$. Its vanishing $i$-th coordinate proves the variation formula.

For either multiplier $M$, `sl2RootSwitch` gives the new Cartan action modulo $N$, with any remaining shift in the opposite root line. It also gives $MTF\equiv bm F$ modulo $N$. By `coordinateMinor_rules`, extending $N$ by the original root line multiplies its minor for $T$ by $a$. Extending by the opposite root line multiplies its minor for $MT$ by $bm$, using that $F$ spans that line. The two minors on $N$ agree because $M$ has minor one there. Combining the formulas with $ab=1$ proves the determinant identity.
