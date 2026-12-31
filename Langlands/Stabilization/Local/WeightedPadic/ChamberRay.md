# Expanding cocharacter values in a Levi

For a torus map \(t:S\to M\), a cocharacter \(\xi\) of \(S\) and
\(b\in F^\times\), `chamberPoint t ξ b` is the rational point
\(t(\xi(b))\). This is the cocharacter point homomorphism applied to
\(b\). If the composite cocharacter is central, its point is central
by evaluation on the base. If the twist of \(M\) fixes the composite,
then it fixes the point by functoriality.

`chamberPoint_height` computes the local height on any rational
character \(\chi\) of \(M\) as
\[
  \log |b|_F\, \langle t^*\chi,\xi\rangle .
\]
Indeed, the exponential of the height is the residue-normalized
absolute value of the character. The evaluation of a character on a
cocharacter value is the integer power given by their lattice pairing.
Taking logarithms gives the formula.

`chamberPoint_contracts` assumes that \(t\) composed with the source
Levi inclusion is \(i:S\to X.G\), and that \(|b|_F>1\). The points of
the dynamic unipotent group for \(i\circ\xi\) are precisely those
contracted by conjugation by the inverse powers of the image of
`chamberPoint t ξ b`. The strict valuation inequality implies that
\(b^{-n}\) tends to zero. Apply
`MatrixRepresentation.mem_unipotent_iff_tendsto_conj` with parameter
\(b^{-1}\) and use the cocharacter homomorphism law to obtain the
inverse powers in `ContractsBy`.
