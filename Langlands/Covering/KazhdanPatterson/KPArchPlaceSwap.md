# Exchanging complementary archimedean factors

Write $g=p(g)q(g)$ for the splitting `KPArchRadial.factors P`. The two maps are homomorphisms with commuting images. Indeed, the component of $q(g)$ at the chosen place is the scalar matrix given by the square root of the local determinant norm. The off-place part commutes with the inclusion by the real and complex complement lemmas of `ArchimedeanPlaceSplitting`. Thus $q(g)$ commutes with $p(h)$ for all $g,h$. Multiplicativity of $p$ follows from the construction and that of $q$ follows by cancellation. The two maps are idempotent and each kills the other's image.

`swapEquiv` is the continuous group automorphism
$$ (g,h) \longmapsto (p(g)q(h),p(h)q(g)). $$
It is involutive by the projection identities. Therefore it has Haar modulus one by `TwoBlockLowerFourier.haarModulus_eq_one_of_involutive` and preserves the product of the chosen Haar measure with itself.

For complex functions put $I(a,b)=\int a(p(g))b(q(g))\,dg$. The change of variables and the integral formula for a separated product prove `integral_exchange`,
$$ I(a,b) I(c,d) = I(a,d) I(c,b). $$
The formula uses Lean's total Bochner integral convention. This internal change of variables lets one compare different complementary weights with the same Haar normalization.
