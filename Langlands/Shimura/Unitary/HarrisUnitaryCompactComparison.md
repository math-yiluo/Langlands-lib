# The norm-one compact group in stabilizer and block coordinates

`harrisUnitaryCompact` is the pullback of the Harris stabilizer along the
unitary inclusion. `harrisUnitaryK` imposes commutation with the distinguished
signature matrix. The two conditions agree by `harrisKInfinity_commute` and
`mem_harrisKInfinity_of_commute`. The corresponding continuous multiplicative
equivalence is the identity on underlying elements of the norm-one group.

The two compact Lie subalgebras impose the same commutation equation on the
distinguished matrix coordinate. Their adjoint actions agree by the two
matrix conjugation formulas. These identities compare the presentations
used by `harrisUnitaryStabilizerPair` and `harrisUnitaryPair`.

Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
§III.1, printed pp. 91–92, describes the chosen complex structure and its
centralizer. Lemma I.7.1(2) and its proof, printed pp. 52–55, give the real
signatures and the resulting unitary factors.

In the Library's matrix model, `harrisDomainHom_I_distinguished` computes
\(h(i)_d=-iJ_d\), and `correctedComplexHom_apply` makes \(h(z)_d\) a
linear combination of \(1\) and \(J_d\). At every other place \(h(z)\)
is scalar. Commutation with \(h\) therefore amounts to commutation with
\(J_d\). On the norm-one group this preserves the two distinguished
blocks and gives the block-diagonal compact subgroup.
