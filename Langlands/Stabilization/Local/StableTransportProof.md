# Equivariance through the proper terms

The argument implements the induction and the translated differences in
Mœglin–Waldspurger, vol. 2, VIII.2.2, pp. 957–959. The inputs are given
in [StableTransport](StableTransport.md).

The theorem `stableTransport` proves `StableTransportStatement` as the
conjunction of `transport`, `centralProjection` and `comparison`.

For `transport`, induct on the dimension of the group.
Expand the two subtractions and pass the linear change of outputs through
the finite sum. The base terms agree. Reindex the proper terms by the given
equivalence and use the induction hypothesis at each smaller group. The
resulting input is a lift of the required transfer by `Intertwines`.
After identifying the two smaller groups, `descends_iff` gives equality for
this lift and the chosen one.

For `centralProjection`, apply `transport` to each central translation,
as an endomorphism of the single system. The projected subtraction
kills every difference $\tau_z x-\chi(z)x$, hence the full kernel of $P$
by the upper bound on it. Choose a linear right inverse of $P$ and compose
it with the projected subtraction. Its value on $Px$ is the value at $x$
because the two representatives differ by a kernel element. Surjectivity
gives uniqueness.

For `comparison` of two projections, write the argument as $Px$ by
surjectivity. Use the defining identities of the descended maps and the
two projection identities. The remaining equality is the transport law on
the common extension.
