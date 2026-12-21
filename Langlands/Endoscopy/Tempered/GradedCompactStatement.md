# Compactness of the quotient by a weight filtration stabilizer

`Langlands.Endoscopy.Tempered.GradedCompactStatement` concerns a topological group $G$ with isotropic flag coordinates $C$ on $F^N$ over a field $F$. The group and field have universe level zero. Suppose a compact subgroup $K$ satisfies `C.ReducesLines K`, the form $B$ is nondegenerate, and its middle block is anisotropic. The last condition says that an isotropic vector vanishing at the first $r$ and last $r$ coordinates is zero.

Let $F^N$ be the internal direct sum of an integer grading $W_i$, where $B(W_i,W_j)=0$ whenever $i+j\ne 0$. Put $U_a=\sum_{i\ge a}W_i$. There is a subgroup $P$ given by
$$
g\in P\quad\Longleftrightarrow\quad \rho(g)U_a\subseteq U_a\text{ for every integer }a.
$$
The left quotient $P\backslash G$ is compact. The statement requires no continuity assumption on $\rho$.

This is a derived geometric lemma for controlling nilpotent orbital integrals in the setting of [AGIKMS, Appendix D.4](https://arxiv.org/abs/2410.13504v3). It combines straightening of the grading filtration with finiteness of the possible coordinate weights.
