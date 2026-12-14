# Detection by incomplete Eisenstein series for equal blocks

`blockSwapProfilePairing` integrates the pointwise complex inner product of
an $L^2$ vector with `blockSwapProfilePeriodization` on representatives of
the norm-one rational quotient. The convention is linearity in the packet.
`blockSwapProfilePairing_eq_inner` follows from `L2.inner_def` and almost
everywhere agreement with a packet map.

`speh_of_blockSwapProfilePairing` treats a cuspidal pair section of equal
block ranks with unitary central characters, cuspidality along the parabolic
and split equivariance. The analytic assumptions are a line pole profile
with the self-pair condition and right quotient continuation at each point.
The local parameters and the proposed Satake multiset enter through the
hypothesis that the pairing vanishes on all `twoBlockProfileDifference`
profiles, with real base greater than one.

The proof takes the linear map of `exists_blockSwapPacketL2` and evaluates
its diagonal formula on a contour to the right of both thresholds, using
`exists_blockSwapSourceGram_shift` on the same integral. Substitution of
the integral pairing into `twoBlock_speh_of_packet_pairing` then gives,
for a pairing nonzero on some profile, the length-two Speh multiset of
classes at parameter one, the prescribed Satake multiset there, and
proportionality of the functional to Laplace evaluation at one. This is a
derived implication. Identifying the Hecke differences for a particular
vector and verifying the analytic hypotheses are separate questions.
