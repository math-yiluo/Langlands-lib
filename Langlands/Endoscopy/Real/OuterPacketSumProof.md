# Equality of the stable coset sum and the full extension sum

`Langlands.Endoscopy.Real.outerPacketSum` proves
[`OuterPacketSumStatement`](OuterPacketSumStatement.md). Both sums have the
same value because every index is stable and the weighted trace at each
index is independent of the extension.

## One value for each index

Substitute $a=q(r)^{-1}$. For each $k$, the separated lift gives stability
under $\varphi(a)$ by [`packetStability`](PacketStabilityProof.md). This
supplies the stability hypothesis of
[`stableExtensionFibre`](StableExtensionFibreProof.md). The ordinary trace
hypothesis at $k$ then gives a unique $b_k$ satisfying `HasPacketTerm`.
Choose these values for the whole family.

Fix $k$ and suppress its subscript. For **any** label $\rho$ extending
$\eta$, the fibre gives a bounded extension $P$ on the space of $\pi$ and
a continuous linear equivalence $e$ intertwining $P$ with $R_\rho$.
The helper `labelledTrace` applies
[`cosetTraceTwist`](../../Representation/RealReductive/CosetTraceTwistProof.md)
with the trivial character and this $e$. Since $P(g,1)=\pi(g)$, the ordinary
trace hypothesis applies directly. The result gives the same twisted trace
$c$ for $P$ and $R_\rho$ with respective right factors $P(1,a)$ and
$R_\rho(1,a)$. Thus $\rho(r)c$ satisfies `HasPacketTerm`, so $b=\rho(r)c$.

To put the weight inside the trace, `scaledTwistedTrace` starts with a
trace-class operator $T$ integrating $f(g)\sigma(g)B$. For $d\in\mathbb C$,
apply the given vectorwise formula at $dx$ to obtain integrability and

$$
 (dT)x=T(dx)=\int_H f(g)\sigma(g)B(dx)\,d\mu(g)
             =\int_H f(g)\sigma(g)(dB)x\,d\mu(g).
$$

By `isTraceClass_smul` and `operatorTrace_smul`, $dT$ is trace class with
trace $d\operatorname{tr}(T)$. Every other witness for the scaled factor
agrees with $dT$ on each vector and hence has that trace. Applying this to
$B=R_\rho(1,a)$ and using $\rho(r^{-1})^{-1}=\rho(r)$ proves that the
trace with the dual label inside is exactly $b$.

## The two finite sums

The stability condition forces the finite set in `HasStableCosetSum` to
be `Finset.univ`. By `labelledTrace` every summand equals $b_k$. Conversely,
take all indices, the function $k\mapsto b_k$ and any label at each index,
using nonemptiness of the label fibres. This characterizes the stable sum
by $z=\sum_k b_k$ and proves its existence and uniqueness.

The witnesses for `HasPacketTerm` already supply one family of extensions.
Given **any** such family $(P_k)$, `HasStableExtensionFibre.evaluate` supplies
labels and traces with $b_k=\rho_k(r)c_k$. Summing gives the universal
clause of `HasOuterExtensionSum` for $z=\sum_k b_k$. Conversely, apply that
clause to the family whose existence the predicate asserts. Each resulting
$\rho_k(r)c_k$ is a packet term, so uniqueness again gives $z=\sum_k b_k$.
Each index contributes once, including when distinct indices carry equivalent
representations.

## Relation to Appendix E.1

The stable sum follows the coset convention of Kaletha–Mezo, (6.1.1), p. 38
(`kaletha-mezo-2605-06922-v1-pdf`), with the cyclic tensor of Kaletha, §7.3,
pp. 57–58 (`kaletha-disconnected-2210-02519-v2`). The full sum uses the
arbitrary extensions of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1,
(ECR), items (5)–(6), p. 196 (`agikms-2410-13504-v3-pdf`). The comparison
keeps the same measure throughout. It assumes the separated lifts and
ordinary traces and leaves the identity with a transferred stable character
outside its scope.
