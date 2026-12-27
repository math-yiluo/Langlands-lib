# Uniform continuation of coefficient equations

This gives a one-variable continuation argument for unnormalized
coefficient comparisons in AGIKMS v3, §1.7, Theorem 1.8.1 and §2.3.
The operator entries use the common entire denominator of `LeviExpansion`.

`LeviParabolic.CoefficientRelation` uses a connected continuation set
$S$, two families of linear forms $u,v$ analytic on flat sections, and
a meromorphic scalar $a$. For each flat input $f$, it assumes
$$
a(z)v_z(A_z f_z)=u_z(f_z)
$$
on a set accumulating at some point of $S$, which may depend on $f$.
`MeromorphicEntry.regularTests` removes the zeros of the common operator
denominator. At the remaining points the finite analytic numerator shows
that every analytic target test pulls back to an analytic source test.
This exclusion is independent of both the section and the functional.

`CoefficientRelation.uniform` also excludes singularities of $a$ near
the chosen interior point. At each remaining parameter extend the given
section to a flat family. The scalar identity theorem and continuity
at that parameter give the comparison on this section. The resulting
punctured neighborhood works for all sections simultaneously.

For the opposite entry $B$, take a second comparison
$b(z)u_z(B_zg_z)=v_z(g_z)$, possibly on another connected domain. Near
a common interior point, substitute $g_z=A_zf_z$ using uniformity.
If $abc=1$ on a set accumulating at that point with $c$ meromorphic
there, the scalar equality holds on a punctured neighborhood.
`CoefficientRelation.opposite` then gives $u_z(B_zA_zf)=c(z)u_z(f)$.
No division by a coefficient at the center is needed.

`MeromorphicEntry.scalar_onDense` treats a separate operator identity
$B_z=c(z)\,\mathrm{id}$ on an accumulating set, with $c$ meromorphic on
the whole line and a flat picture for the common source and target.
Transporting every algebraic dual test from the fiber at zero gives
analytic tests on flat sections. The same uniform regularity argument
extends the identity to a punctured neighborhood of every point.
Separation by the algebraic dual and `OnDense.of_punctured` give a single
dense open set of operator equality. Passing from a single coefficient
to such an operator identity needs additional representation theory.
