# Galois descent for stable components

The component factor in James Arthur, *A stable trace formula II. Global descent formulas*, §3, pp. 40–41, Proposition 3.1(iii), involves fixed geometric components. The stable component group used in geometric descent is defined by points of a quotient scheme. `stableComponentFixedEquiv` identifies these two constructions for the full point centralizer in a connected reductive group in characteristic zero.

More generally let $H$ be smooth and affine over $F$, let $m$ model the fppf quotient by the identity component, and let $L/F$ be Galois with $L$ algebraically closed. `Components.Model.fixedEquiv` gives a multiplicative equivalence

$$m(F) \simeq \big(H(L)/H^\circ(L)\big)^{\mathrm{Gal}(L/F)}.$$

First extend the quotient model to $L$ and express its comparison on points in affine coefficient coordinates (`onGeometric`). Naturality of conjugation along the projection proves equivariance on representatives, hence on all components. Over the algebraically closed field the comparison is bijective. Its injectivity detects fixed points and its surjectivity lifts every fixed point, giving `onFixed`. Affine Galois descent for the quotient group gives the stated equivalence, also for infinite Galois extensions.

`fixedEquiv_spec` computes the affine coordinates after extension. Applying it to a rational representative proves `fixedEquiv_comparison` by functoriality. The special case `stableComponentFixedEquiv_map` therefore agrees with the natural map on rationally represented components. The proof of surjectivity on fixed components requires no rational lift in $H$.
