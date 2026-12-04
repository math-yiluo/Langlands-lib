# Common constituents at infinity for the Harris transfer

`commonInfiniteConstituent_of_involution_equiv` uses the infinite matching data
`IsInfiniteTransfer` for the actual division-group summand. In its matrix
chart the division involution agrees with conjugate inverse transpose followed
by conjugation by a fixed unit. Multiplying the isometry for conjugate inverse
transpose on the source by the operator of that unit gives the isometry for
the chart involution. This step uses the norm-preserving action and the
composition law of the representation.

The source action is assumed irreducible on its full adelic Hilbert space. The
finite and infinite factors commute and generate the adelic matrix group.
`exists_isometric_constituent_equiv_comp` therefore gives the twisted isometry
of the specific irreducible constituent occurring in the infinite transfer.
Together with `divisionAdelicInvolution_ofInfinite`, this supplies a common
irreducible Hilbert constituent at infinity for the transferred summand and
its involutive pullback.
