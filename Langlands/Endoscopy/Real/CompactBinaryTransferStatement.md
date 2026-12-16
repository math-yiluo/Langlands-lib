# Compact binary transfer with a Haar measure on the point

This specializes the outer character identity (ECR) in AGIKMS, Appendix E.1, pp. 195–196 (`agikms-2410-13504-v3-pdf`) to the norm-one torus over the reals with the trivial pure twist. For matching on a single coset see Kaletha, (7.2.1) (`kaletha-disconnected-2210-02519-v2`), and for synchronization of measures see Kaletha–Mezo, §6.5 immediately before Lemma 6.5.3 and §6.6, pp. 48–52 (`kaletha-mezo-2605-06922-v1-pdf`). The equivalence with synchronization, including its necessity, is a deduction for this example.

## Matching and traces

Write $G$ for the real special orthogonal group in the binary model for $d<0$, and identify it with the circle by the rotation chart $e$. The pinned involution $\theta$ inverts the circle. A test $f$ on $G$ stands for its translate to the outer coset. The statement uses continuous tests on this compact group. The twisted orbit through any $t\in G$ is the whole coset by `IsRotation.transitive`. Its stabilizer $K_t$ has two elements. The endoscopic group is the point, since the connected centralizer in the dual torus of an outer element is trivial.

`MatchesPoint` specializes the transfer equation to this single orbit. The stable orbital integral on the point is $F(())$. The geometric term is the twisted orbital integral on $K_t\backslash G$ multiplied by `absolute` on the geometric point $e^{-1}(t)$ with trivial twist and the `fullClass` of the chosen outer element of the full parameter centralizer. By `absolute_trivial` this coefficient is one, independently of the chart on the dual and of the pairing. The module proves the resulting equation `matchesPoint_iff` and uniqueness and existence of the matching function on the point. The latter result concerns the equation using the Bochner integral. Integrability for continuous tests is a separate assertion of the statement.

`PointTrace` uses `HasTraceOn` for the trivial Hilbert line over the point. For any Haar measure $\kappa$ on the full point group, `pointTrace_iff` computes the trace as $\kappa(\{()\})F(())$, by the integrated line formula and uniqueness of the operator trace. `TransferIdentity` requires this trace and both the refined sum and the arbitrary-extension sum of the compact binary packet to have a common value on every matching pair. Moving the volume into the function on the point gives `transferIdentity_iff`, an equivalence with `PointIdentity` with scalar $\kappa(\{()\})$. In one direction take the orbital integral as the point test. In the other multiply the matching function by the point volume.

## Synchronization

The map $1-\theta$ has angular derivative two. For Haar measure $\eta$ on $K_t$, `Synchronized` asks that at every $x\in K_t$,
$$
\eta(\{x\})\,|\operatorname{angleMap}'(0)|=\kappa(\{()\}).
$$
This is the density comparison for the differential of $1-\theta$ between the two copies of the Lie algebra of the circle, with zero Lie algebras for the kernel and the point. The module proves `IsRotation.synchronized_iff` by exhibiting the two distinct elements, translating each singleton to the other and adding their masses. Synchronization is exactly $\eta(K_t)=\kappa(\{()\})$.

## Statement

`CompactBinaryTransferStatement` asserts uniqueness and existence of a perfect bicharacter on the two twisted cohomology groups and the following comparison for a rotation chart for each negative discriminant and chosen complex square root. For every stable real Weil section there is an outer centralizer element. Given Haar measures on the circle and the point, each $t$ admits a synchronized two-sided Haar measure on $K_t$ and a compatible quotient measure. For any two-sided stabilizer Haar measure and any compatible quotient measure, each continuous test gives an integrable orbital function and has a unique matching test on the point. For every outer centralizer element, dual chart and perfect pairing, the character identity for all matching tests holds if and only if the two measures are synchronized.

The packet, extensions, and specialized transfer factor are the concrete ones of `CompactBinaryPacketStatement` and `CompactBinaryFactorStatement`. The statement gives a comparison for that model and makes no assertion about general endoscopic transfer.
