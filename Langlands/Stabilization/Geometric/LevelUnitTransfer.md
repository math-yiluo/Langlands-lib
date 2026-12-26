# Transfer of the unit in the difference (10.12)

James Arthur, *A stable trace formula I. General expansions*, §8, pp. 105–108,
specializes Proposition 8.1 to \(M=G\) to obtain Corollary 8.2. The identity
(8.3) enters §10, pp. 138–139, when the two proper endoscopic sums in
(10.12) are paired. `LevelUnitTransferStatement` states this application
for the stable basis maps of `AuxiliaryTransfer`.

Assume `UnramifiedGroupTransferStatement`, the \(M=G\) case of (8.2).
`GroupRow` specifies a local model for this calculation, with a single
extension of coefficient one and a single extension for the identity datum
on its quasi-split target. In particular the model uses a nonempty set of
additional places. The rows use the transferred functions of (8.1) with
the unramified normalization of `UnramifiedLeviSystem`.

Fix \(V\subseteq S\), a test \(f\) at \(V\), an unramified unit \(u\),
and matching representatives \(g_e\) of \(f\) at the proper data on \(V\).
`TransferProducts` includes an injection of these data into the proper
data on \(S\) preserving their weights. For each old datum, `UnitProducts`
requires that the target be unramified outside \(V\), identifies the two
unit orbital integrals with the respective rows of (8.1), and describes
the image of a stable product. An irrelevant first component has empty
image. The image equation is imposed only on products in the stable
subtype. Off products of a stable first component and a stable bounded
class, assume both test values vanish.

For a datum outside the injection, assume that the enlarged test vanishes
at nonproduct images and that the bounded factor of each product image
comes from a row whose target ramifies outside \(V\). In particular no
transfer representative on \(V\) for this new datum is required.

Under these hypotheses, `UnitTransfer` gives equality of the stable values
of \(g_e\otimes u'_e\) with the corresponding image values of
\(f\otimes u\), and vanishing of the latter for the new data. With the
two form support hypotheses and matching at both levels, `complete`
uses these identities to construct `LevelTransfers` with the prescribed
family \(g_e\) at \(V\).
