# The height of an apartment cocharacter

This is a sign calculation for the translation used in `FacetHeckeRealization`. For a cocharacter $\psi$ with apartment pairing $w$ and a rational character $\chi$, `InApartment.eval_map` evaluates $\chi(\psi(b))$ as $b^{w(\chi|_T)}$ for $b\in F^\times$.

To identify the exponent, restrict the character along the cocharacter. The resulting endomorphism of the multiplicative group is an integral power map. Evaluate after extension to the separable closure at the image of a uniformizer. The defining equation of `InApartment` and the restriction comparison `Chart.character_point` give the same value with exponent $w(\chi|_T)$. Infinite order of the geometric unit implies equality of exponents. Evaluation over the original field then gives the formula for every $b$.

The particular unit `SplitTorusValuation.uniformizerUnit` has normalized order one. The definition of `valuationHeight` puts a minus sign on this order, so the height at this point is $-w(\chi|_T)$. Its inverse has positive pairing.
