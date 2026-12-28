# Langlands–Shelstad embeddings for a scaled norm system

`ScaledEmbeddingStatement` gives the algebraic change of the matrix part of a Langlands–Shelstad embedding for a scaled set of roots. Assume a `NormModel`, a signed indexing of its roots by the nonzero multiplicities in a finite set $R$, orbit choices $C$ on $R$, and Weil χ-data there. The transported choices give an embedding. Every such embedding has its graph in the model group, is multiplicative on the Weil variable, and acts by the prescribed dual action on the torus. For two sets of χ-data the two matrices computed using $C$ differ by left multiplication by the image of the orbit product for the quotient of the data. For arbitrary representatives the same formula holds up to one dual torus coboundary.

The indexing map is $x\mapsto m(x)N(x)$. On the image of the support, `indexBack` recovers the original index. `NormModel.Embeds` means `IsChiEmbedding` with the characters pulled through this inverse. `NormModel.matrix` uses the transported representatives and auxiliary choices, the positive system from the model base, and one fixed choice of Weyl twist for each $w$. For $z=C.\mathrm{imageProduct}(\chi'/\chi,m)$ with the pairing, actions and indexing understood, the general formula is
\[
c'(w)=j\bigl(z(w)\, w(t)t^{-1}\bigr)c(w)
\]
for some $t$ independent of $w$. The common construction gives the formula with $t=1$.

This is an intermediate result for comparing the two embeddings in the twisted third factor. It applies to one system at a time. The model supplies a reduced root pairing with the indicated scaled root set, a dual splitting, simple lifts and Weyl twists. The statement does not construct these inputs for endoscopic data or assert continuity.

## Sources

- `langlands-shelstad-1987-definition-transfer-factors`, SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`, §§2.1 and 2.5–2.6, especially (2.6.3), for orbit cochains and admissible embeddings.
- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 p. 40 for the two embeddings and §4.6 pp. 48–49 for change (4.6.3).
