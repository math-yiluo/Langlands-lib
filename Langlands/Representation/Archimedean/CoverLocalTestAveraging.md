# Compact left averages of local cutoffs

`compactAverage_coverLocalTest_mem_schwartz` averages the left translates
of a test obtained by pulling back a smooth ambient function \(f\) to the
cover, restricting it to an open set \(U\), and extending it by zero. Write
\(a\) for the covering projection followed by the ambient realization.
The theorem assumes \(U\cap a^{-1}(\operatorname{tsupp} f)\subseteq C\)
for a compact set \(C\subseteq U\). The weight and the translating map
\(j\) are continuous on a compact Hausdorff space \(X\) with a finite Borel
measure. The Borel measure on the cover is finite on compact sets.
`coverSchwartzLocalTestAverage` packages the resulting average as an
element of the cover Schwartz space.

The ambient recursion starts with \(f(vu)\) and differentiates in the
direction \((0,d_i(u))\), where \(d_i\) is the corresponding ambient left or
right velocity. Each word is smooth and vanishes off the inverse image of
the ambient support under multiplication. On the cover, \(v\) is the
projection of the inverse translating element. Inside each translated
open set the ambient formula and the chain rule give the derivatives.
Outside the translated \(C\) the witnesses vanish locally. The two open
regions cover the parameter and group coordinates, so the witnesses are
jointly continuous. Differentiation under the compact parameter integral
gives the orbit derivatives. They are supported in \(j(X)C\), which gives
integrability against all the algebraic weights.

Bernstein and Krötz give the convolution formula for a compactly supported
measure against a Schwartz function in *Smooth Fréchet Globalizations of
Harish-Chandra Modules*, §12.1.5, p. 62 of arXiv v3, immediately after
Lemma 12.6. For cutoffs on a finite central cover, the ambient product
recursion uses the linear projection to handle the individual translates
before integration.
