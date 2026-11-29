# Transport of an invariant ideal on the Čech relation

For a flat cover and a group-scheme Čech datum, suppose an ideal sheaf on
the group has equal pullbacks along the source and target projections.
`Datum.invariantIdealIso` identifies the two pullbacks of its actual ideal
module on the relation. The identification commutes with the two
inclusions into the structure module.

Both relation projections are flat by their pullback squares. For each
projection the actual structure-kernel base-change comparison identifies
the pullback module with the kernel of the pulled-back closed immersion.
Use equality of the pulled-back ideals to identify these two kernel
modules. The flat kernel comparison preserves the inclusions, so their
composite does as well.

Transport on a test-scheme relation arrow is the pullback of this
comparison, with the canonical identifications of iterated pullbacks.
The structure-module comparisons make it preserve the inclusions.
On the diagonal over the group, the inclusion is monic, so its
preservation identifies the transport with the identity. On the
scheme of composable arrows, the last endpoint is flat, so the
corresponding inclusion is also monic. This detects equality of the
composed transport with the transport of the composite arrow. Pulling
back the two checks proves the identity and composition laws on all
test schemes.

This is the module identification belonging to an invariant divisor in
Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.5, proof of
Theorem 1 under condition (a), printed p. 160 (PDF p. 167). The literature
ID is `bosch-lutkebohmert-raynaud-1990-neron-models` and the file SHA-256
is `16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
