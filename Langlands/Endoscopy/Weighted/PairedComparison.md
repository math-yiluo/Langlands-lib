# Comparing the two unit forms on separate tori

This is a derived version of the passage by central shifts in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.4.4–8, pp. 303–309. It uses the prime bound from I.6.1 (Hyp),
p. 157, as in II.4.1, p. 300. The argument restricts both logarithmic
expansions to matched sequences.

Write $V$ for the subspace of stable geometric distributions defined by
`geometric P.B (classFilter H.q)`. For a shift $b$ in the stable torus,
`InducedShifts.shiftedStable` sends $\delta\in V$ to the induced
endoscopic sum evaluated on its translate by $b$. On the ordinary torus,
`shiftedTransferred` evaluates the ordinary form after applying the
transpose of test transfer and then shifting by $a$. The tests, Haar
coordinates, auxiliary tower and coefficients are those of the unshifted
forms `H.endoscopicUnit` and `H.transferredUnit`.

For each `PairedArcs` with $b_n=D(a_n)$, `pairedRecovery` obtains two
linear maps $P_E,P_T:V\to\mathbb C[X]$. For each $\delta$ the shifted
values at $b_n,a_n$ differ from $P_E(\delta)(n),P_T(\delta)(n)$ by
sequences tending to zero. The two values at zero are the respective
unshifted forms. This uses `weightedShift` separately on the two tori
with their coordinate radii. Finite orbital support on the ordinary side
follows by `geometricTransfer` and `orbitalSupport`. The stable side uses
the auxiliary expansions on the given stable distribution.

`shifted_eq` assumes the local expansions and vanishing in `H.Germs`
and equality of the regular sums at every regular index. The ambient
regular rows give detection and support control for `GermSupports`.
The full Levi rows give transfer commutation under translation. The
centralizer calculation puts the translate in the equisingular subspace
in general position near one, where `GermSupports.eq_of_regular` applies.
The resulting equality is eventual on each matched sequence, with the
threshold allowed to depend on $\delta$. By uniqueness for polynomial
approximation, `PairedArcs.eq_of_generic` gives $P_E=P_T$.

`paired_iff_regular` and `eq_iff_regular` use existence of the pair under
the dimension bound of `InducedRegular` and the root count bound of
`InducedShifts`. At residue characteristic at most five the nonzero
source roots must also be closed under negation. Evaluating at zero gives
equality on $V$. In the converse direction `InducedClasses.regular_of_eq`
tests this equality on regular distributions. This comparison is conditional
on `InducedClasses`, `InducedShifts` and `H.Germs` for the given induced
family over a characteristic-zero nonarchimedean local field. It does
not construct those data for an arbitrary group.
