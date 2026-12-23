# The dual centre and restriction to the simply connected torus

`DualModelCentreStatement` gives a criterion in any [dual model](DualModel.md) of a connected reductive group $G$ over a number field. For the maximal torus $T$ of a choice $a$, let $T_1$ be its preimage under the simply connected cover of the derived group. For $z\in\operatorname{Hom}(X_*(T_{\bar F}),\mathbf C^\times)$ the criterion is

$$j_T(z)\in Z(\widehat G)\quad\Longleftrightarrow\quad z|_{X_*(T_{1,\bar F})}=1.$$

Here $j_T$ is `DualModel.embed` and the restriction is `toScDual`. In particular two lifts of the same element of the Kottwitz group differ by a central element after embedding. This is the ambiguity in the choice of $s$ on p. 396 of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), proof of Lemma 9.7, in the case of a torus centralizer. The source is `kottwitz-1986-elliptic-singular-terms`, SHA-256 `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`.

The criterion is an internal consequence of the root description in `IsDualEmbedding`. The image of the cocharacter map from $T_1$ is the coroot span by `Choice.corootImage_eq_corootSpan`. These coroots are exactly the weights of the polynomial additive root groups of the dual model. Central elements act trivially on each such group. Conversely a torus element killing these weights acts trivially on the Lie algebra because every nonzero torus weight there gives such a polynomial root group by exponentiation. The connectedness of the dual group then implies centrality. The module states the criterion.
