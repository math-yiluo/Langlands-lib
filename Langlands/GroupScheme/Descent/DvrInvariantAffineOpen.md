# An affine fibre-dense open in an effective open over a DVR

Let an invariant open of a smooth separated group scheme have a cartesian
quotient along an affine fpqc cover of the spectrum of a DVR. Assume the
cover is injective on points and the group scheme upstairs is Noetherian.
Then `InvariantOpenQuotient.exists_fibreDense_affineOpen` gives an affine
invariant subopen, fibre-dense in the original open, with a cartesian quotient.

The structural morphism of the quotient is smooth, separated and
quasi-compact by descent along its cartesian square. Apply
`smoothDvrFibreDenseAffineOpen` to the quotient. Its chosen affine open has
affine preimage along the affine cover. The flat quotient projection lifts
generizations from this affine open. The base images of the lift and the
original point agree after applying the cover, so injectivity on base points
makes the lift a same-fibre generization. Restricting the cartesian quotient
to the chosen open preserves the relation identity.

This implements the affine shrinking in Bosch, Lütkebohmert and Raynaud,
*Néron Models* (1990), §6.5, proof of Theorem 1 under condition (a), printed
p. 160 (PDF p. 167), using the fibre-dense affine open from §6.4 Lemma 4,
printed p. 155 (PDF p. 162). The literature ID is
`bosch-lutkebohmert-raynaud-1990-neron-models` and the file SHA-256 is
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
