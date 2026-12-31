# Passing from component order to a test on geometric points

`descentNeutral` proves `DescentNeutralStatement`. It compares the
component factors in Mœglin–Waldspurger, vol. 2, VII.3.2–4, pp. 789–791,
and VII.5.8, pp. 828–830.

## Fixed geometric components

Write \(q\) for the projection of geometric centralizer points onto the
cosets of the image \(H\) of the identity component. The proof first
checks that \(q(g)=q(h)\) implies \(q(\sigma g)=q(\sigma h)\). Indeed
one can lift \(g^{-1}h\) to the identity component, apply \(\sigma\) to
that lift, and use equivariance of the inclusion. Thus testing
\(q(\sigma g)=q(g)\) on one representative gives the condition on all
representatives in `Input.FixedXi`.

The coset of the identity is fixed. If there is only one fixed coset,
any \(g\) with \(g^{-1}\sigma(g)\in H\) for all \(\sigma\) has this
coset and lies in \(H\), since \(q(1)=q(g)\) is equivalent to \(g\in H\).
Conversely, choose a representative of any fixed coset and apply the
test to obtain equality with the identity coset. Thus the test is
equivalent to `Nat.card` of `Input.FixedXi` being one. For a connected full
centralizer, the inverse of `IdentityComponent.connectedIso` lifts
every geometric point, so the test follows without a Galois hypothesis
on that point.

## Conditional comparison of the parameter identities

Fix a good inner parameter. Write \(m\) for the number of fixed cosets at
its chosen representative and \(B\) for `descended` there. The positive
factor in VII.3.2, p. 789, is \(m\). To compare it with the reciprocal
factor of VII.5.8, `DescentReciprocal.value` rescales \(B\) by \(m^{-2}\)
with the same representative and descent map. Assume `SA` agrees with
this value at every good inner parameter. The first conjunct of
`DescentReciprocalStatement` then reduces the equation in VII.3.2 to
\(m=1\) or \(B=0\). Where \(B\ne 0\), the fixed-coset calculation
identifies the first alternative with `Test`. Where \(B=0\), the equation
holds automatically. This proves the equivalence with `OnSupport`.

The assumed norm charts for the specified `OutsideChanges` give
`RootComparison` by `DescentRootPlacesStatement`,
and `DescentOuterStatement` excludes particular inner twists. With these
inputs `ParameterDescentStatement` gives VII.3.2 from VII.3.3. For the
converse, apply VII.3.2 to the whole fibre over a good parameter.
`ParameterPlacesStatement` gives goodness on this fibre by the root
tests of VII.1.7 (3), p. 765. Congruence of the fibre sums and then
of the finite weighted sum identifies the transfer terms. The proof uses
`finsum_mem_congr` without a finiteness assumption on the fibres.
The principal term agrees by VII.3.2 when present.

This identifies the expansion with
`AE` at all good parameters. The hypothesis that `AE` agrees with the
invariant distribution at good nonexceptional parameters gives VII.3.3.
Finally, connectedness of the full centralizers on the indicated support
gives both identities by the two equivalences.
