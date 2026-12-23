# Recovery of paired packets from supported tests

The packet prescription of AGIKMS, *Local intertwining relations and
co-tempered A-packets*, §5.4, Theorem 5.4.1,
leads to a compatibility question when a parameter is already tempered.
This module gives an internal criterion for comparing two packets at the
same parameter using character evaluations.

For a test \(f\), write \(v_f(\pi)=\Theta_\pi(f)\).
`ECR.Spectrum.SpansSupport` asks that for every component class \(s\)
before the central quotient and every test \(f\) supported as prescribed
by \(s\), the vector \(v_f\) belong to the complex span of the \(v_t\)
for the chosen tests \(t\) at \(s\). This formulation works even when
the spectrum gives only a predicate on test functions.

`matches_of_spanning` assumes that the two distributions agree on those
generators, the irreducible characters are linearly independent, and both
packets are multiplicity-free. For the full even orthogonal group,
`RecoveryComponents` also requires splitting of tests by component and
a determinant action on each packet. The result is a bijection of
occurrences preserving both labels and pairings.

The proof writes each distribution as a linear form in \(v_f\), so the
equality extends to supported tests. For a representative \(x\) of a
class in the quotient, evaluation at \(x+s_\psi\) cancels the Arthur
shift. The factor given by the component index in `SourceTests`
cancels the normalization in `distribution`. On the other component the
determinant action gives vanishing. `SourceTests.eq_packet` now identifies
the two formal packet vectors, even without multiplicity freedom.
Finally `PairedPacket.matches_of_packetVector` uses the vector at zero to
identify the labels in both directions. Injectivity of each labelling
gives inverse maps. Reading off the coefficient at each label in every
vector gives equality of the two pairings.
