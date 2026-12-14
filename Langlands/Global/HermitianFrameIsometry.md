# Preservation of additive measure by isometries of Hermitian triples

`measurePreserving_of_phaseInversion` gives a criterion for a continuous additive automorphism $T$ preserving a character pairing to preserve Haar measure. Write $T_*\mu=c\mu$ by uniqueness. For the Fourier transform defined by the pairing we then have
$$
\mathcal F(f\circ T)=c\,(\mathcal Ff)\circ T.
$$
Integrating gives another factor of $c$. If Fourier inversion at the origin holds for both tests, this gives $f(0)=c^2 f(0)$. A single test nonzero at zero forces $c=1$ since $c$ is nonnegative.

`splitFrameEquiv` acts independently by a real continuous linear automorphism and a finite continuous additive automorphism. For the trace pairing of a simple rational algebra with a symmetric unit coefficient, `integral_frameFourier` deduces inversion at zero from shifted Poisson summation under the row test conditions. If a continuous test and its transform satisfy the lattice box bounds, `HermitianBoxRow` supplies those conditions also after precomposition with the split automorphism. Scalar multiplication preserves the conditions, so the change of variables formula supplies the required inversion for the transformed test.

Thus `measurePreserving_splitFrameEquiv` applies to a split isometry given one such test nonzero at zero. `exists_frameBoxTest_one` constructs a lattice box test taking value one at zero using a smooth compactly supported bump. Its Fourier bounds must still be supplied when applying the criterion.
