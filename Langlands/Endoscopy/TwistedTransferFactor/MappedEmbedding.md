# Mapping a scaled embedding into a common group over the Weil group

`MappedEmbeddingStatement` transports the scaled embedding calculation along a homomorphism into a group $A$ over $W$. Given the model and such a map, a signed indexing of its roots, orbit choices and Weil χ-data, there is a mapped representative $b:W\to A$. Each representative is a homomorphic section of $\pi:A\to W$ and acts on the torus image by the prescribed dual action. Changing the data multiplies $b(w)$ on the left by the torus image of the scaled orbit product times a coboundary.

`NormModel.InAmbient` takes the map on the model subgroup of $\mathrm{GL}_n(\mathbf C)\times W$. It must respect projection to $W$ and restrict on the dual torus to the given $i$. `Represents` requires a homomorphism $b$ obtained by mapping the graph of an actual `NormModel.Embeds` representative. For changes from $\chi$ to $\chi'$ the formula is
\[
 b'(w)=i\bigl(z(w)\,w(t)t^{-1}\bigr)b(w),
 \qquad z=C.\mathrm{imageProduct}(\chi'/\chi,m),
\]
with a single torus element $t$. This algebraic formulation allows the two embeddings used in the twisted third factor to originate in matrix models of different dimensions. No injectivity of the ambient map or continuity is required here.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 p. 40 for composition of each embedding into the ambient L-group and §4.6 pp. 48–49 for change (4.6.3).
- `langlands-shelstad-1987-definition-transfer-factors`, SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`, §2.6, especially (2.6.3), for the embedding under change of χ-data.
