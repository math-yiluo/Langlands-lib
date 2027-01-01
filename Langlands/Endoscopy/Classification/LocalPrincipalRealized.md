# Principal transfer for the measured packet model

`LocalSystem.PrincipalRealizedStatement` gives a criterion for the principal
case of Xu, *On Mœglin's parametrization of Arthur packets for p-adic
quasisplit Sp(N) and SO(N)*, Canad. J. Math. 69 (2017), Appendix A,
pp. 946–950, equation (A.1). The application is the ECR1 step in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3,
proof of Theorem 5.4.1, p. 102. The criterion uses the Library's
[measured norm geometry](AubertPrincipalGeometry.md).

Fix a local system $L$ and an Aubert family $U$ for its packet table.
At any co-tempered key $x$ within the degree bound, take the GL comparison
$Y$ for the swap specified by $U$. The following data are hypotheses.

* The duality $U.J$ is the duality of the model $M$. At the zero ordered
  label the model satisfies `M.Induction x 0 Z.ambient` for the chosen
  charts $Z$, with the prescribed relabelling of the packet rows.
* `Y.PrincipalGeometry F Z e` supplies a common rational realization
  of the matching relations at both keys. It includes compatible factors
  and measures, twisted cut charts, reductive models on the ordinary side
  and the [rational ray conditions](AubertNormDescent.md). The local field
  $F$ for the norm datum may differ from the GL matrix field.

The conclusion is

```lean
(L.transfer K).PrincipalAubert x U.J Y.transport.inputTrace Y.cuts
```

For every finite virtual character whose values on matching tests agree
with the transported GL trace, the ordinary Aubert dual agrees on matching
tests with the signed sum of the twisted cut traces. Both GL distributions
use the coordinates and Haar measure at $x$. This is the compatibility
argument of [`AubertFamily.principal_of_aubert`](LocalAubertTransfer.md).
The character relation at the original key is needed for that application
only. Existence of the packet model and its measured geometry is outside
this implication.
