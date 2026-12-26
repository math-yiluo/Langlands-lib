# Independence of the sign and restriction of its presentation

For a fixed algebraic closure $\Omega/F$ in characteristic zero, `HasGroupSign F Ω G ε` means that some `SignModel` for $G$ has sign $\varepsilon$. This uses the adjoint twisting cocycle of a quasi-split inner form, its lifted defect in the centre of the simply connected cover, the character defined by the half-sum of positive roots, and the resulting two-torsion Brauer class. The construction comes from R. Kottwitz, *Sign changes in harmonic analysis on reductive groups* (1983), pp. 291–292, especially (2) and (3).

`SignModelRestrictionStatement` gives three consequences.

* For a field extension $K/F$ with algebraic closure $M/K$, let $j:\Omega\to M$ be an $F$-embedding and let $\varphi$ be a continuous homomorphism of Galois groups satisfying $\sigma j=j\varphi(\sigma)$. For any $K$-isomorphism $G_K\cong H$, every pair of models for $G,H$ satisfies `SignPresentation.IsRestriction` along $\varphi$. This compares actions and central characters and allows a change of lift by a locally constant central cochain. The assertion concerns the presentations before reading the sign from the Brauer class.
* For a connected reductive $G$ the sign exists and is unique, allowing all choices in the model over the fixed closure.
* For such a $G$ and an $F$-isomorphism $G\cong H$, the sign predicates agree for every $\varepsilon$.

The first assertion supplies the compatibility needed for independently chosen local models when using the global product formula on p. 297.
