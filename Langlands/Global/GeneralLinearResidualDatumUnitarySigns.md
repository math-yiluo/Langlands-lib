# Propagating sign identities from imaginary parameters

`DatumGramContour.HasUnitarySigns` asks for the sign identity on purely
imaginary parameters sufficiently close to zero. For each increasing pair
of equal labels, on the hyperplane where those coordinates are equal,
right multiplication of a Weyl slot by their transposition must negate
the coefficient. The neighbourhood may depend on the pair and the slot.

`HasUnitarySigns.equalitySigns` proves `HasEqualitySigns` at every exponent
with nonincreasing real parts, provided `HasDominantBounds` holds. This is
a continuation argument for the sum of two coefficients after multiplying
both by the full product of unit differences. That product is nonzero on
the imaginary slice. The argument uses only the open domain of the cleared
coefficients and their holomorphy there.

First, for a purely imaginary $y$ on the equality hyperplane, apply the
identity theorem to $w\mapsto wy$ along $[0,1]$, starting with real $w$
near zero. This gives vanishing at $y$. Next, for $z$ near the ordered
exponent $s$ on the hyperplane, use
$w\mapsto w\operatorname{Re}z+i\operatorname{Im}z$ and start with purely
imaginary $w$. The real segment of parameters stays in the domain for
$z=s$ by ordering. The tube lemma supplies one open neighbourhood of $s$
where the same holds for all $z$. Vanishing at $w=1$ and cancellation of
the product away from its zeros give the claim.

`HasDatumPacketEvaluation.speh_of_unitary_signs` then applies the ordered
Speh criterion for more than one block. It assumes that in every coroot
chart an inversion continuation satisfying the imaginary sign condition
can be chosen.
