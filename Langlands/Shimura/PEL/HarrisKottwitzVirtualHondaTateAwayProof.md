# Applying the prime-to-p Tate action to a field centralizer

`virtualAwaySplitting` proves `VirtualAwaySplittingStatement`. The field action restricts to its own centralizer, and there it commutes with every element. This defines the required algebra structure before choosing a prime.

For $\ell\ne p$, the geometric Tate rank theorem gives finite dimensionality, using smoothness and connectedness to supply a relative dimension. Apply `virtualTwistTate` to see that the extended action is faithful and realizes every endomorphism commuting with virtual Frobenius. As $\rho(g)$ is virtual Frobenius, `virtualFieldCentralizer` identifies the scalar extension of the geometric centralizer with all operators commuting with $M$ on the Tate space. Compatibility on pure tensors identifies the structural scalar action. The matrix description over each common extension now follows from `virtualLocalEnd`.
