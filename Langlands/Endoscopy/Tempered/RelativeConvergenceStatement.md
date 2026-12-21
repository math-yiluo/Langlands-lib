# Convergence for matrices over a finite extension

`Langlands.Endoscopy.Tempered.RelativeConvergenceStatement` combines the
filtration and measure arguments for nilpotent terms as in [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189. It is a sufficient criterion for convergence.

Let $F$ be a characteristic-zero nonarchimedean local field and $E$ a finite
extension. Equip both with complete nontrivial ultrametric norms making $E$
a normed $F$-algebra. Use a finite coordinate index with decidable equality.
Let $G$ be a locally compact second countable subgroup of the matrix units
over $E$ acting by conjugation on an $F$-linear subspace $L$ of matrices
closed under commutators. Assume the exponential gives an open partial
homeomorphism from $L$ to $G$ taking zero to one, with zero in its source.

For $E$-subspaces $W_i$ of the coordinate space indexed by integers, write
$U_a=\sum_{j\ge a}W_j$ and let $R_k$ consist of $z\in L$ sending $U_a$ into
$U_{a+k}$ for each $a$. Suppose the subgroup $P$ given by $gU_a\subseteq U_a$
for all $a$ has compact left quotient. For a continuous $F$-linear $t:E\to F$,
assume each $R_k$ is the left annihilator of $R_{1-k}$ for the form
$t(\operatorname{tr}(zy))$. Take $x\in R_2$ such that for each $k>0$ every
element of $R_k$ equals $[x,y]$ for some $y\in R_{k-2}$.

Use Borel measurable structures on $G,L,H=G_x$ and $H\backslash G$, with
measurable multiplication on $H$. For any two-sided Haar measures on $G,H$
and compatible measure $\nu$ on $H\backslash G$, every Schwartz–Bruhat
function $f$ on $L$ gives an integrable orbit function $Hg\mapsto f(g^{-1}\cdot x)$.
The integrals against $\nu$ are realized by a distribution on $L$.
