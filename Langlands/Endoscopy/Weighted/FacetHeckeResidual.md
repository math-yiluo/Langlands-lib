# A lift and the residual Bruhat factors of a graded translation

The two decompositions used here come from the two-alcove Bruhat theorem
`Inherited.twoAlcoveBruhat_of_lattice_lift` and the inclusion of an incident
alcove fixer in a point fixer. We assume `FacetKPLatticeStatement` and
`IwahoriWeylLiftStatement`. The inherited chart has a base position $v_0$
and an invariant frame, and the rank bound $N$ satisfies
`WaldspurgerGood N (ringChar k)` and `Module.finrank ℤ D.X ≤ N`.
The decompositions address the first index and the residual cell in
`Transport.Indexes`.

For `Inherited.residualBruhat_of_lattice_lift`, both alcoves have $v$ in
their closures. If $g$ fixes $v$ and $g=a h b$ is its Bruhat decomposition,
then $h=a^{-1}g b^{-1}$ also fixes $v$. The motion lifted by $h$ fixes $v$
by uniqueness of the transported position with invariant displacement.

In `Inherited.At.exists_index_lift`, the left alcove is incident to $v'$ and
the right alcove to $v$. Removing the two outer factors from the given
translation $m$ leaves a lift $h$ still transporting all bounds from $v$ to
$v'$ with the same valuation height. The geometric adjoint of $h$ is
invertible. Thus the split bounds at $n v$ and $v'$ agree for its motion
$n$, which identifies all their root values. Evaluation of the projected
displacement on rational characters gives the height of the lift, so
injectivity of evaluation determines the prescribed central height. The
compact coset characterization yields $m=h x$ with $x$ in the compact at $v$.

`Inherited.At.exists_residual_indices` applies the first decomposition to
$x$ with the chosen twisted and lower alcoves. The outer factors reduce to
the simultaneous stabilizers of the corresponding filtrations. The middle
factor acts on each grade by the reduction of a lift, hence transports its
filtrations by the residual motion. The first lift $h=m x^{-1}$ has grade
maps given by composing the action of the reduction of $x^{-1}$ with the
prescribed maps. Composing back with the product of the three reductions
cancels this action on every grade.
