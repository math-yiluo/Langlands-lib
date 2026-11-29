# Finite approximations of constant terms on Siegel cones

`HasConstantTermConeApproximation` expresses the conclusion of
`EisensteinConstantTermWeakApproximationStatement` for a specified function
family, target Iwasawa height and Siegel data.

`HasConstantTermConeApproximation.of_coneShift` starts with a finite
approximating sum whose basis functions meet the shift and growth
conditions. Its hypotheses use a second threshold `t'` with `t' ≤ t` and
`t' ≤ 1`. Membership in a weak chamber is a lower bound on every
simple-root norm, so the weak chamber of threshold `t'` contains the weak
chamber of threshold `t` used in the conclusion. The growth bound for the
basis functions and the polynomial bound for the remainder are assumed on
the weak chamber of threshold `t'`. The norm of the remainder is assumed
invariant under left translation by the central split component at every
point `g` of the group. The remainder is assumed to satisfy the recurrence
equations of `HasConeShiftEquations` for the translations named there.
`ConeShiftDecay.exists_coneBound` then gives a uniform estimate on the
weak chamber of threshold `t` with exponential rate `ε δ / 4`. The basis
bound passes to that chamber by the inclusion. Taking the larger of the
coefficients for the basis bound and remainder estimate gives the single
coefficient in the conclusion.

`HasConstantTermConeApproximation.sum` combines finitely many
approximations with smooth scalar weights of norm at most one. Each
original basis function retains its subspace and shift, with the weight
absorbed into its coefficient. The triangle inequality adds the
remainder bounds. A common positive rate works since the cone radius is
nonnegative when there is at least one simple root.

This is the cone step of Delorme, *On the spectral theorem of Langlands*,
Advances in Mathematics 426 (2023), 109107, §5.1, with the finite
approximation supplied as data.
