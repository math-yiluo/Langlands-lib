# Twisted stack counts from compact traces on coarse schemes

`dmTrace` proves `DMTraceStatement` by combining the stack comparison
`dmComparison` with the coarse trace formulas `degreeScheme` and
`degreeLattice`.
Write \(c\) for the projection to the geometric component group of \(G\)
and \(\sigma\) for geometric Frobenius.

Given finiteness of the coarse twists in all positive degrees,
`compareDegreeMass` applies the comparison in each degree \(n>0\).
It takes the resulting proofs of finiteness of the stack twists together
as a family, before introducing the coefficient field or the character.
For any invariant character in characteristic zero the comparison gives
equality of the weighted cardinalities, including the contributions of
all inner stack automorphisms on the stack side. Multiplying by the
common order \(\#(\ker c)^{\sigma^n}\) gives equality of the two
normalized masses. Both use the original group \(G\).

* When \(G\) has finite type and the coarse scheme \(X\) is separated of
  finite type, `degreeScheme` gives the required coarse
  finiteness. For an invariant component character \(\kappa\) the mass
  comparison for \(\kappa\circ c\) followed by the scheme formula gives the trace
  of powers on the compactly supported character spaces of \(X\).
* For a represented lattice quotient, `degreeLattice` gives
  the compatible action of \(Q\) on \(Y\) and finiteness of the original
  coarse twists on \(X\). The inverse of the given coefficient
  isomorphism \(e_K\colon\overline{\mathbf Q}_\ell\simeq K\) gives
  `CharZero K`. Thus the comparison applies directly over \(K\) to
  \(\chi\). The lattice formula for \(\chi\) trivial on the lattice
  provides the invariant quotient character \(\xi\), its pullback
  identity after applying \(e_K\), and the compact trace on \(Y\)
  transported by \(e_K\).

In each case the proof keeps the family of operators supplied by the
scheme or lattice formula. Only the equality of the normalized mass
with the alternating trace of their powers is composed degree by degree.
