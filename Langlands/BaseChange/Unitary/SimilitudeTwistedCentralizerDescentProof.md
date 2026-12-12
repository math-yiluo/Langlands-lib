# Proof of descent of the commutant of an ordered norm

The ordered norm identity `apply_orderedNorm` gives
\(\tau(N)=y^{-1}Ny\), so the twisted adjoint fixes \(N\). By induction, its
\(m\)-th power is conjugation by the first \(m\) factors of the ordered
norm followed by \(\tau^m\). Thus its \(l\)-th power acts by conjugation by
\(N\). The commutant of \(N\) is the fixed algebra of this \(l\)-th power,
so both the twisted adjoint and its inverse preserve the commutant.

The restriction to the commutant is \(\sigma\)-semilinear and has period
dividing \(l\). Its fixed algebra identifies with the fixed algebra in
the ambient algebra because an element fixed by the twisted adjoint is
also fixed by its \(l\)-th power. The equivalence `cyclicFixedAlgEquiv`
extends scalars from this fixed algebra and sends a pure tensor to the
scalar times the corresponding element of the commutant.
