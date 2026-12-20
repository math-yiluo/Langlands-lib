# A finite splitting after restriction

`Langlands.Endoscopy.Tempered.ResidualSplittingStatement` is the representation-theoretic step in passing from a full packet to connected constituents as in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Remark 1.6.2 on pp. 22–23 and Remark D.2.2 on p. 182. The motivating example is restriction from the full even orthogonal group to its special orthogonal subgroup.

Let $H$ be an open normal subgroup of finite index in a topological group $G$. For an irreducible admissible complex representation $\pi$ of $G$, the restriction to $H$ is admissible and admits a `Splitting` in the sense of `GenericCoefficientStatement`. Thus it has a finite family of irreducible admissible summands with $H$-equivariant inclusions $i_a$ and projections $p_a$ satisfying

$$
p_a i_a=1,\qquad p_a i_b=0\quad(a\ne b),\qquad \sum_a i_a p_a=1.
$$

The summands can be taken in the universe of the original representation and indexed in `Type 0`. Repeated isomorphism classes are allowed.

The algebraic basis for this statement is finite generation and semisimplicity of the restriction in `Langlands.Representation.Category.FiniteIndexRestriction`. A direct sum of simple submodules can therefore be taken finite. Admissibility descends because open subgroups of $H$ are open in $G$, and the fixed vectors of a summand embed in the corresponding fixed vectors of the restriction.
