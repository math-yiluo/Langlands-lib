# Compact evaluation in real block induction

`realCompactEvaluation` is the compact lifting step for the induced function model in the translation argument of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, I.7, p. 630, equation (12). It is derived from `compactSliceExtension` and injectivity of compact restriction.

For an ambient pair module $X$, suppose a complex linear map $t$ from $X$ to the product of the compact-finite block spaces intertwines the compact Levi action. Then there is a compact intertwiner $g$ from $X$ to the compact-finite normalized induction at the given parameter, with normalized slice at the identity equal to $t$. The assertion concerns compact equivariance only.

`realCompactMap` identifies the compact group of the function model with the maximal compact subgroup used by the real pair. Translation followed by `realInducedEvaluation` gives the normalized slice at the translating element. Thus these evaluations separate induced functions, and evaluation at the identity intertwines the compact Levi.

For each $x$, the proof takes the chart $k\mapsto t(kx)$. Compact Levi equivariance gives covariance, the weak continuity axiom gives continuity of each scalar coordinate, and the translates lie in the image of the finite-dimensional orbit span of $x$. The extension theorem realizes the chart by an induced function. Compact restriction is injective, so these functions depend linearly on $x$. Comparing translated slices proves compact equivariance and evaluation at the identity gives $t$.
