# Testing the norm on the regular part of a split cover

Let $Y$ be the curve family of the parameter $a$. For any map $\nu$ from
$Z$ to the split cameral cover of $Y$, take the inverse image in $Z$ of the
regular semisimple locus in $Y$. On this open, `RegularTorusFrame.tautological`
uses the two projections of the split cameral cover to choose a toral lift
and a point of the splitting cover. The pullback identities verify both
coordinates. The map to $Z$ is the open immersion.

`factor_regular` shows that any regular frame with a lift to $Z$ mapping to
its split point comes from this construction. First factor the lift through
the open by regularity. Matching the two coordinates of the split point
then identifies the restricted frame.

Given a deck action and restriction of units, `UnitRestriction.regularNormMap`
applies `splitNormMap` to this frame. Suppose a global homomorphism $q$ from
the power of the restriction of units to the specialized group pulls back to
`regularNormMap`. Then `isNormChart_of_regular` gives the product over the
translated sheets on **every** compatible framed test. Indeed,
`comp_eq_normAt` uses naturality of the base change adjunction in the target
to evaluate the equality on tests over the open. Apply the factorization
above and take the character coordinates of `normAt`.

This local verification of the character formula is derived from the induced
torus norm of Ngô, *Fibration de Hitchin et endoscopie*, Lemma 6.6,
pp. 30–32, and the marked split cover in *Le lemme fondamental pour les
algèbres de Lie*, Proposition 4.10.3, pp. 72–73. Existence of a global
extension is a separate issue.
