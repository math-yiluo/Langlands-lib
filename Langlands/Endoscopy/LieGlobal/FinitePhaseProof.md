# Proof of the finite-adelic phase identity

The theorem `finitePhase` proves the [scalar assertion](FinitePhase.md).
Write \(L_m\) for the finite-adelic lattice attached to a divisor \(m\).
The [lattice duality formula](../../Global/RankinSelberg/SchwartzBruhatProof/Duality.md)
identifies its annihilator for \(\psi_f(xy)\) with \(L_{n_\psi-m}\),
where \(n_\psi\) is the conductor divisor. These lattices are compact,
open and form a basis at zero. Applying the formula in both directions
proves the small and large annihilator conditions for self-duality.

For compact \(K\), the open locus \(\psi_f(xy)=1\) contains
\(\{0\}\times K\). The tube lemma gives a neighborhood of zero whose
product with \(K\) remains in this locus. Taking a lattice in that
neighborhood places \(K\) inside the dual lattice, proving compact open
exhaustion. Expanding \((x+y)^2/2\) gives the specified polarization,
and the half phase is locally constant and of modulus one.

Now suppose the field is totally complex and the adelic quotient is
compact. Use the [separated identity](PhaseSeparation.md) with one
coordinate and Gram matrix \(1\), expressing the standard character as a
rational multiple of the trace character. The [archimedean test](ArchPhase.md)
gives a strictly positive inverse integral \(r\) and a nonnegative Fourier
integral \(s\). On the one-coordinate finite row the product rule for
Weil indices gives precisely the scalar index \(z=\gamma(q)\).
The [local pairing theorem](LocalPhase.md) on that row gives a test with
nonzero inverse integral \(I\) and Fourier integral \(t z I\), with \(t\)
the nonnegative square root of the Fourier inversion constant.
Thus \(c s t z I=r I\), where \(c\) is the Haar ratio. Cancel \(I\)
and take norms. Since \(|z|=1\), this yields \(cst=r\), and \(r>0\)
then gives \(z=1\).
