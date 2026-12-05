# Tempered vanishing of determinant-twisted traces

`Langlands.BaseChange.kappaTwistedTemperedTraceVanishing` proves
`KappaTwistedTemperedTraceVanishingStatement.{u,uW,uV}`. The field \(F\) is a
characteristic-zero nonarchimedean local field in `Type u`. The hypothesis tests
irreducible admissible tempered representations on spaces in `Type uW`, and the
conclusion covers irreducible admissible representations on spaces in `Type uV`.
Both use the same test function, Haar measure and continuous finite-order character
\(\kappa:F^\times\to S^1\).

`CharZeroLocalField.topologicalData` supplies the \(p\)-adic realization with the
given field and topology. The theorem uses local constancy to view \(\kappa\) as
a smooth unitary complex character \(\chi\). Its proof uses continuity and the
circle-valued condition, and the target includes the finite-order hypothesis.
For an irreducible representation, a nonzero \(\kappa\)-intertwiner is bijective
by Schur's lemma. The proof transports it along the universe lift to apply the
Langlands classification in the carrier universe `max u uV`.

The subspace in `determinantStableLanglandsTraceSpan` is the kernel of evaluation at
the given test function. For a datum with stable blocks, take the determinant-twisted
family of the normalized inductions of the unramified twists of its tempered blocks.
Its trace on the test function is a Laurent polynomial by `characterFamilyTrace_regular`.
On the unitary torus the twisted blocks are tempered and irreducible. Their normalized
induction is irreducible and tempered by `normalizedProduct_irreducible_tempered`.
`exists_irreducible_smoothRep_equiv_of_separable` realizes that induction in `Type uW`,
and the proof transports the twisting operator and the trace to that model. A zero
transported operator gives a zero trace directly. For a nonzero operator the tempered
hypothesis applies.

The Laurent polynomial therefore vanishes by `finiteLaurent_eq_zero_of_eval_unitary`.
Its value at the real determinant parameters gives a standard-module trace by
`exists_standardCharacterTrace_eq_familyTrace`. The span theorem gives membership
in the evaluation kernel for the lifted irreducible trace. Invariance of the trace
under conjugation gives the desired vanishing on the original carrier.

The local argument adapts Deligne–Kazhdan–Vignéras (1984), A.2.a, Variante 1,
printed p. 45, and the field-automorphism version of Henniart–Lemaire (2011),
II.5.14, Proposition 1 (1), printed pp. 114–115. The paired page of
`KappaTwistedTemperedTraceVanishingStatement` gives the source locators and their
relation to the determinant-twisted formulation.
