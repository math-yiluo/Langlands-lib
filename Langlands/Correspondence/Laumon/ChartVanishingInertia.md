# Inertia on a strict chart

Fix a field \(k\), a ring map \(\iota:A\to\texttt{endStrictRing}\ k\), a
chart \(f:X\to\operatorname{Spec}A\), a commutative condensed coefficient
ring \(\Lambda\) and a complex \(B\) of \(\Lambda\)-modules on \(X\).
For an element \(\sigma\) of inertia satisfying the compatibility with
\(\iota\), the maps on the strict chart and its special fibre are
identities by `strictChartGalois_of_mem_fixingSubgroup` and
`strictChartSpecialGalois_of_mem_fixingSubgroup`.

`normalizeIdentityPullback_specialFibreAction` shows that the normalized
action on the special pullback is the identity. It applies the
identity-square computation of `VanishingInertiaAction` to the square for
the special immersion and the projection pullback. The proof uses
`generalize_app` from `VanishingCyclesMapsReduction` to abstract the
derived pullback comparisons both in the goal and in the equation
provided by that computation. This lets the kernel check the same
equation with the comparisons as variables.

`normalizeIdentityPullback_nearbyCyclesAction` identifies the normalized
action on nearby cycles with the Galois-layer action by
`nearbyCyclesAction_of_mem_fixingSubgroup`. Normalization cancels the
identity-pullback isomorphism appearing before the Galois-layer map.

`pow_normalized_vanishingAction_eq_one` takes an action on the vanishing
cycles satisfying `IsVanishingCyclesAction`. Its triangle compatibility
supplies a morphism from the pullback of the specialization triangle to
the triangle. After normalizing it to an endomorphism of the distinguished
triangle, the first component is the identity. If the Galois-layer action
on the second vertex induces the identity under a homological functor
\(H\) into an abelian category, the square-zero calculation bounds the
action on \(H(\Phi(B))\). Its \(m\)-th power is the identity whenever
multiplication by \(m\) kills \(H(\Phi(B))\).
