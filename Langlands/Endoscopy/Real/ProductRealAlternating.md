# Which oriented Fourier sums are character numerators?

Assume `IsConnectedRealPoints`, a connected compact Cartan with positive system, a Haar measure on the norm-one group, a frame with independent forms and an orthogonal section matching a discrete real sum. Write $\tau_a$ for the weight lift of an oriented exponent $a$. The real Weyl group acts on the cover by maps $w_z$ with imaginary signature $\epsilon(z)$.

`IsWeylAlternating` requires

$$
\tau_a\circ w_z=\tau_b\quad\Longrightarrow\quad d(b)=d(a)\epsilon(z).
$$

`existsUnique_weightedCharacter_iff` says that this is necessary and sufficient for a unique family of complex class weights $f$ satisfying

$$
\Delta(y)\sum_C f(C)\Theta_C(\bar y)=\sum_a d(a)\tau_a(y)
$$

on the regular cover. Here $\Delta$ is the Weyl denominator. The alternation test uses the actual real Weyl action. It imposes no equation between distinct orbits.

Indeed, `exponentWeights` evaluates the numerator coefficients of the weighted sum at each $\tau_a$. By `weightedCharacter_iff_orientedSum` this function must equal $d$, and conversely this equality suffices. On each support the function is the class weight times the individual class coefficient. Thus `classNumerator_translate` proves alternation.

For the inverse, `descendWeights` uses `classPartition` to pick one exponent per class, taking the identity in the real Weyl coordinate. Divide $d$ there by the nonzero coefficient of that class. This recovers the original weight for every weighted sum. Conversely, each other exponent in the class is a real Weyl translate, and for alternating $d$ the two coefficients transform by the same signature. Thus the recovered weights work at every exponent. The two inverse identities give uniqueness without fixing an absolute sign for any class character.
