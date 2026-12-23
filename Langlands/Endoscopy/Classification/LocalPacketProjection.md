# Recovery with a determinant action on the reference packet

For the full even orthogonal character comparison in AGIKMS §5.4,
Theorem 5.4.1, availability of the determinant action on the proposed
packet can itself depend on identifying that packet. The internal
criterion `ECR.Spectrum.matches_of_reference` uses just the action on
the reference packet \(M\). It assumes multiplicity freedom of \(L,M\),
linear independence of the character evaluations and equality of the
distributions on tests generating the supported evaluations in the
sense of `SpansSupport`. `ReferenceComponents` requires splitting tests
by component and the determinant action on \(M\) in the full even
orthogonal case only.

Linearity extends equality to supported tests. In the disconnected
case, let \(v,w\) be the formal vectors of \(L,M\) at the image of a
representative \(x\). Put \(d=\det(x)\) in \(\mathbb Z/2\), and write
\(t\) for determinant twisting. `projected_packet` proves

\[
  v+(-1)^d t(v)=w+w.
\]

On component \(d\) the left side evaluates to twice the value of \(v\),
which agrees with that of \(w\) after accounting for the Arthur shift.
On the other component the two terms on the left cancel and the action
on \(M\) gives vanishing on the right. Splitting tests and applying
linear independence proves the vector identity.

At a label of \(M\), the right coefficient is \(2\) or \(-2\).
Each term on the left has coefficient in \(\{0,1,-1\}\), so the first
term has precisely the coefficient of \(w\). At a label absent from
\(M\), apply the identity at \(x=0\). Both left coefficients are zero
or one, so both vanish. Such a label is absent from \(L\) as well.
This yields equality of the vectors everywhere. The other groups use
`packetVector_eq_of_supported` directly. The occurrence bijection and
pairing follow from `PairedPacket.matches_of_packetVector`.
