# Proper Levi parameters from compact integrated action

For a genuine irreducible summand of the covered Levi quotient,
`LeviSummand.HasCompactAction` asks for a Haar measure for which every
continuous compactly supported scalar test acts by a compact operator.
The action used here is the restriction of the right regular representation.

`BlockQuotientMeasure.r1Space_leftCoset` separates distinguishable cosets.
Indeed, if the cosets of $a,b$ cannot be separated, any sufficiently
small neighborhoods of $a,b$ contain $u,v$ with the same coset. Then
$v u^{-1} a$ has the coset of $a$ and can be taken in the preimage of any
open neighborhood of the coset of $b$. This gives the separation property
needed for continuity on $L^2$ even without a closedness hypothesis on the
subgroup. Joint continuity of right translation descends by the open
quotient map. Continuity of composition by measure preserving maps on
$L^2$ gives continuous orbits, which restrict to the invariant subspace.
Second countability of the covered Levi gives strong measurability.

`KPLeviParameter.of_integratedLevi` combines this with the construction of
compact block tests in `KPLeviRootGroup` and the parameter criterion in
`KPLeviCompactParameter`. For a shape with at least two blocks, it uses
Mezo's first assumption, the comparison of finite completions, compactness
of the additive adele quotient, and a summand satisfying both the indicated
local induction property and `HasCompactAction`. Compactness of the
integrated action is a hypothesis of this deduction.
