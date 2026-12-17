# The character of an intertwining word on a packet table

In the notation of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
§1.10, pp. 31–33, the packet side of the comparison at a word $u$ is
weighted by the pairing at $s_u$. The matching datum is indexed by
$s_\psi s_u$. The distinction is important for co-tempered parameters.

`PacketTable.Transfers.Operators.wordCharacter` is the unnormalized linear
form on the entire test space

$$
f\longmapsto\sum_{j\in\operatorname{Occ}(\Pi_\psi)}
  \langle s_u,\pi_j\rangle_\psi\,\Theta_{\pi_j}(f).
$$

Here `p.component z` gives the unshifted representative. Both sides of the
trace computation omit the same component index. The distributional comparison
in `LocalIntertwiningStatement` restores that normalization and uses the
shift by `sArthur` for matching.

`Summands.trace_scalar` computes the trace of the self-map composed with the
integrated test operator. Decompose this finite-rank composite by the identity
resolution on its output. For each piece, cyclicity moves the inclusion to
the input. Equivariance then moves it through the integrated action. The
self-map acts by a scalar on this inclusion, and retraction leaves the scalar
times the constituent character. This works for infinite-dimensional modules
and for summands in a different universe from the induced space.

`traceSum_eq_of_acts` applies this calculation once per residual occurrence.
Reindexing by `N.matchOcc` identifies the resulting dependent sum with the
word character, using `N.preserves` for each target label. Every copy of a
repeated residual class contributes separately. The scalar equation here is
required on **every** intertwining map into the induction, and the summands
come with inclusions, projections and a specified occurrence bijection.

`alir_of_scalar` uses the compatibility supplied by these same scalar witnesses
and the all-test equality. Given ECR2 and `LocalIntertwiningStatement` it
deduces the distributional relation on the same packet table. This computes
the forward passage from the scalar action used in Lemma 1.10.2 and Corollary
1.10.7 under the stated realization hypotheses. It does not construct the
packet, prove the scalar action of §§6–7, or infer the converse from traces.
