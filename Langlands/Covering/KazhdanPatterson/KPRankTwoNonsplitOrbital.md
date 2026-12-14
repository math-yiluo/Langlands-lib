# Orbital functionals and the Weyl factor

Fix a [good parameter](KPRankTwoNonsplitLimit.md) $q$ and an arbitrary regular right-invariant measure on the left quotient by the centralizer of $M(q)$. The corrected star lift lies over $M(q)^n$ and commutes with the section over the centralizer (`star_commutes`).

`integrable_orbit` uses the [continuous descended orbit function](KPCoveredRadicalDescent.md). Intersect the test support with the closed condition that the projected parameters equal those of $M(q)^n$. These parameters are nonsplit, so the projected upper right entry never vanishes there. The image of this compact set under projected coordinates, dilation of the second coordinate by $B(q)^{-1}$ and the inverse chart is compact. It bounds the support downstairs by `scaled_coord`. Continuity and compact support give integrability.

`orbital_form` now realizes the covering orbital integral as a complex linear functional on Schwartz–Bruhat tests. It depends only on the indicated projected parameter fiber. Conjugating the test changes the descended integrand by a right translation, since any two lifts of a group element induce the same conjugation. This proves invariance and allows the [test reduction](KPRankTwoNonsplitTest.md).

For $q=(a,d)$, put $D=a^2-d$ and let `weight` be $w(q)=\sqrt{|D|/|D|^n}$, viewed in $\mathbb C$. This is locally constant near a nonsplit pair by continuity of the valuation and isolation of nonzero values. `weyl_weight` rewrites the [power Weyl factor](KPRankTwoSlopeWeyl.md) as $|B(q)| w(q)$ times the original factor.

In `match_upper`, suppose $g(t,v)$ gives the covering test on the rescaled star orbit. At the original chart point $(t,v)$ the integrand is $g(t,B(q)v)$. The [measure calculation](KPRankTwoNonsplitMeasure.md) cancels the factor $|B(q)|$. This proves the integral identity for a linear test equal to $w(q)g$ in the chart. Finally `good_of_regular` obtains nonvanishing of the slope from nonvanishing of the Weyl discriminant of a regular semisimple power, and transfers regularity to the companion by conjugation.
