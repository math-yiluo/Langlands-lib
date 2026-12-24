# Adjoint-stable conjugation of a prescribed representation

Let \(G\) be connected reductive over an `RCLike` field \(k\) and
let \(\rho\) be a closed matrix representation on a finite index set.
`exists_starStable_conjugate` gives a closed representation \(\sigma\)
on the same index set, with image on \(k\)-points stable under conjugate
transpose, and a matrix \(p\) over \(k\) such that
\[
  \sigma(x)=p\rho(x)p^{-1}
\]
on all those points.

This refines the construction in `SelfAdjointRealizationProof` by
retaining the change of basis. In the complex case the ring equivalence
with the complex numbers transfers algebraic closedness, so
`exists_posDef_form` applies. When the imaginary unit vanishes, the
real part embeds the field into a universe lift of the complex numbers.
The proof transports the norm, verifies the scalar tower over the reals,
and applies `exists_posDef_form_of_real` to obtain the form over \(k\).

In both cases the positive definite matrix \(J\) makes the range of
\(\rho\) stable under \(g\mapsto J^{-1}g^*J\). The representation
`positiveFormConjugate` is closed and its range is stable under ordinary
conjugate transpose. Its evaluation formula supplies the equality above
with `PositiveFormNormalization.normalizingMatrix` as \(p\).
