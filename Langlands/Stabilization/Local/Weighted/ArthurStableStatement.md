# Comparison with Arthur's stable equations at unit weights

`ArthurStableLaws` compares the defining recursion of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.10(8), pp. 217–218, with Arthur, *A stable trace formula
I. General expansions*, §6, p. 81 for the coefficient and pp. 83–84
for (6.2)–(6.3) at the identity Levi datum. See also Local Theorem 1
on p. 86.
The group and Levi twists are the identity. `StableInputs` requires
quasi-splitness and trivial Weil class. The conclusion includes triviality
of the character and the unit weights in `LocalSystemB.unit`.

For every proper parameter the index using the full ambient centre
agrees with the index using its Weil-fixed part. With the same invariant
and smaller stable inputs, the MW integral satisfies Arthur's two
equations. Every solution gives the same stable integral on the specified
stable geometric subspace, including the Haar measure lines. One can
take $H$ to be the whole dual.

For another presentation there is a unique matching of representatives
by their central cosets. Assume `Matched` and `ProperLevis` as defined in
`ArthurStable`. For every solution of Arthur's equations the difference
of the stable integrals on the class of a compact test is exactly the
difference of the two noninvariant $J$ terms on that test. Thus measured
agreement is equivalent to equality of the $J$ inputs there.

This distinguishes agreement of the stable recursions from the choice
of singular normalization. MW, vol. 1, II, introduction, pp. 181–183,
keeps Arthur's equisingular definition but gives an example at a singular
element with a correction involving $\log|2|_F$. The observation at
II.1.9, p. 212, that $B=1$ recovers the unscaled MW integral refers to that MW
normalization. For regular support the application uses the common
ordinary normalization and matching proper terms, as in II.1.10,
remark (ii), p. 218, and III.1.1, p. 314. The statement does not infer equality
of independently normalized singular inputs or prove Arthur's stability
theorem.
