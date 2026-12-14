# Initial comparison for a regular virtual reference

`VirtualReference.HasInitialComparison` asks for a member of the comparison space for the given twisted operator, abelian scheme and endomorphisms which becomes invertible over the Witt fraction field.

`initial_of_bimodule` uses the ordinary norm conjugator over the unramified field. Its period identity gives the hypothesis of `Comparison.initial`, since the distinguished field element acts on the right through the prescribed endomorphism. The action on the left is unchanged. For `VirtualReference.initial`, the two-sided identification comes from `exists_witt_reference` for the supplied reference, and its generator identity identifies that endomorphism with virtual Frobenius. This uses regularity, division and matching of the norm. It imposes neither a polarization comparison nor one-step Frobenius equivariance.
