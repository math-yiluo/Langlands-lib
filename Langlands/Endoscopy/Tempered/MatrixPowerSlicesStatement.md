# Power frames for matrix groups over a local field extension

`Langlands.Endoscopy.Tempered.MatrixPowerSlicesStatement` is a matrix
version of `TracePowerSlicesStatement` for the regular orbit comparison
of [AGIKMS v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4,
pp. 188–189. It uses the ground field for both differentiation and
centralizer coordinates, even when the matrix entries lie in an extension.

Let $F$ be a nonarchimedean local field of characteristic zero with
complete nontrivial norm. Let $E$ be a finite normed extension with
ultrametric norm. Use entrywise maximum norms on matrices over $E$.
Let a locally compact subgroup $G$ of the matrix units act continuously
by conjugation on an $F$-linear matrix space $Y$, compatibly with scalar
multiplication. Assume $Y$ is closed under commutators. Let $t:E\to F$
be linear and suppose $t(\operatorname{tr}(yz))$ separates $y\in Y$
as $z$ varies over $Y$.

For $j=0,\ldots,n-1$ take $u_j\in E$ and $k_j\in\mathbb N$ with
$\sum_j 2k_j=d$. Put
$$
v_j(w)=u_j w^{k_j},\qquad \chi_j(w)=t(\operatorname{tr}(u_j w^{k_j+1})).
$$
Assume $v_j(w)\in Y$ for every $w\in Y$. On a locus $P$ assume that
the $v_j(x)$ are independent over $F$ and span the centralizer of $x$
in $Y$. For each $x\in P$ assume every nonzero square multiple of $x$
is conjugate to it, in the setting with a Borel measurable structure on $G$.

The conclusion `PowerSliceData` gives a continuous family of linear maps
$C_w(z)=\sum_j z_j v_j(w)$ from $F^n$ into $Y$. At each $x\in P$ the
map $C_x$ is injective, and $C_w$ has image the Lie centralizer for all
$w$ sufficiently near $x$.

Take Haar measures on $G$ and $F^n$, an exponential chart $e$ through
the identity, and $s\in F^\times$ of norm less than one. Suppose a
character germ of dimension $d$ has regular distributions given by orbit
terms $N_r$ at $x_r\in P$. Let a nonempty row $A$ with points $X_j$
cover one full fiber of $\chi$ by conjugacy. Require distinct orbits
within each family. Assume `FrameMass` with the coordinates $e\circ C$
at each point, with constants $c_r\ne0$ and $a_j$ respectively. Whenever
$x_r$ is in the closure of all $s^{2m}g^{-1}\cdot X_j$ with $m\ge0$ and
$g\in G$, assume the row weight is $\Delta_r a_j/c_r$. Then $\chi$ is
continuous and invariant, and `A.RegularSlices D s Δ` holds.
