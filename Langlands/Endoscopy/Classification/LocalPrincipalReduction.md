# Conditional principal Aubert comparison

`LocalSystem.PrincipalReductionStatement` specializes the deduction of
(A.1) from (A.2), induction and (A.3) in Xu, *On Mœglin's parametrization
of Arthur packets for p-adic quasisplit Sp(N) and SO(N)*, Appendix A,
pp. 946–950. The application to a co-tempered key is the principal case
of the argument for ECR1 in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3, proof of Theorem 5.4.1, p. 102.

Fix the common `LocalSystem` $L$, extension $K$, bound $n$, an Aubert
family $U$, and a co-tempered key $x$ of degree at most $n$. The GL
comparison $Y$ uses the swap of `U.source x h c`. For
[principal parabolic data](LocalPrincipalData.md) $A$ assume the classical
normalization `A.Normalized U.J`, the Jacquet comparison `A.Jacquet` and
the induction implication `A.Induction`. The conclusion is exactly

```lean
(L.transfer K).PrincipalAubert x U.J Y.transport.inputTrace Y.cuts
```

It quantifies over every finite virtual character giving the input trace
on all matching tests. The output is the signed sum of the cut traces in
the target GL coordinates. This proposition supplies the compatibility
hypothesis of `AubertFamily.principal_of_aubert` with the key change
provided separately by `GLComparison.principalKeys`.

The finite identity in [the sign statement](LocalPrincipalSigns.md)
accounts for the multiplicities in the alternating sum. This reduction
leaves the normalization and both transfer inputs as hypotheses. It does
not construct the packet system or establish them for a geometric choice
of data.
