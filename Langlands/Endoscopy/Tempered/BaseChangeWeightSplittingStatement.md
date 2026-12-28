# Rational weight summands after base change of a group scheme

`Langlands.Endoscopy.Tempered.BaseChangeWeightSplittingStatement` gives the geometric descent used to separate the zero and root summands in the Weil-index calculation of AGIKMS, Appendix D, proof of Lemma D.3.1 (arXiv:2410.13504v3, p. 187). This auxiliary statement applies more generally to the conjugation action attached to a morphism $i:T\to G$.

Let $K/F$ be Galois, let $G$ be an affine group scheme locally of finite type over $F$, and let $T$ be a commutative group scheme becoming a split torus over $K$. Take a Galois root set $R$ in the character lattice of $T_K$ containing all nonzero weights occurring in $\operatorname{Lie}(G_K)$. The action on characters and the semilinear action on the Lie kernel are the canonical ones for this base change.

There exists an injective $F$-linear map from $\operatorname{Lie}(G)$ to $\operatorname{Lie}(G_K)$ whose values are those of `baseChangeFixedLieEquiv`. Its vectors are fixed, the semilinear maps preserve the bracket, and they carry every weight space into the corresponding transported weight space. The preimages of the zero weight space and the sum of the $R$-weight spaces are complementary. Their respective images span these geometric subspaces over $K$.

There is no finite-degree assumption on $K/F$. The support assumption and the splitting of the source over $K$ are explicit. Identifying the zero weight space with the Lie algebra of a maximal torus requires further hypotheses.
