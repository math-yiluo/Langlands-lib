# The adelic product formula

`Langlands.Endoscopy.TransferFactor.Global.GlobalProductStatement` states
the assembly in Langlands and Shelstad, *On the definition of transfer
factors*, `langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`,
§6.3, (6.3.1)–(6.3.2), and §6.4, Theorem 6.4.A and Corollary 6.4.B.
Every product here includes the assertion that the factors equal one
outside a finite set.

For a pair $a=(\gamma_H,\delta)$ with the global data of `GlobalProduct`,
the four rational terms have combined product $\prod_v A_v(a)=1$.
For two such pairs with a common relative presentation, the statement
gives
$$\prod_v\Delta^{(v)}(a;b)=d(b)/d(a).$$
Finally fix $\gamma_H\in H(F)$ and local factors on $G(F_v)$ satisfying
`IsNormalizedFamily`. For every $\delta\in G(\mathbb A_F)$ of which
$\gamma_H$ is an adelic image it gives
$$\prod_v\Delta^{(v)}(\gamma_H,\delta_v)=\Delta_{\mathbb A}(\gamma_H,\delta).$$
Here $\delta_v$ is the actual coordinate `AdelicGroupPoints.atPlace`.
The rational reference and normalization of §6.4 are part of the family
hypothesis. This last conclusion has the form used in `AdelicTransferStatement`.

The explicit premises collect the individual formulas in
`RootProductStatement` and `TorusProductStatement`, the pairing comparison
in `AdelicPairingStatement`, and the orbit and independence results in
`AdelicOrbitStatement` and `AdelicIndependenceStatement`. They include the
same geometry `IsRealization`, the global duality statement of
`Stabilization.Elliptic.AdelicTorusDuality` and the corresponding torus
naturality, variation and localization premises. As in `GlobalProduct`,
the local presentations and the comparison of local and global classes
are data for this implication.
