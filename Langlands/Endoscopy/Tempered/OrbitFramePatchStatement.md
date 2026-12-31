# Whittaker patches from a prescribed stabilizer mass

`OrbitFramePatchStatement` compares the normalization of an existing orbit
integral with the one used to isolate a Whittaker coefficient. It is a local
measure calculation for the regular nilpotent term in AGIKMS, Appendix D.4,
p. 189.

Work over a complete nonarchimedean local field of characteristic zero. Let a
locally compact second countable group $G$ with two-sided Haar measure $\mu$
act continuously on a finite-dimensional space $Y$. Fix a linear topological
embedding $i$ into a finite-dimensional complete normed algebra, a monoid map
$\rho$ from $G$ into the algebra, and a chart $e$ at zero representing the
exponential under these maps, with $e(0)=1$. Let $N$ be an orbital term for
$\mu$ with point $x$ such that $i(x)$ is nilpotent. The action on $x$ is by
conjugation under $\rho$, $d$ represents $[i(x),-]$, and the orbit map has a
local section at $x$ continuous there and taking $x$ to $1$.

Let $dy$ be the self-dual measure for a nontrivial unitary additive character
$\psi$ and a symmetric perfect form $\beta$ for which $d$ is skew-adjoint.
On sufficiently small compact open sets $U$ assume
$\mu(e(U))=v\,dy(U)$ with $v>0$. Fix coordinates $C:E\to\ker d$ and additive
Haar measure $db$ on $E$. For each of two compact open additive subgroups
$M,L$ of $Y$, require the annihilator under $(z,y)\mapsto\psi(\beta(z,d(y)))$
to be the subgroup plus $\ker d$.
Assume $N$ has frame mass $dy(M)/db(C^{-1}M)$ under $e$ and $C$.

Write $P$ for the annihilator of $L$ under $\psi\circ\beta$. For every
sequence of nonzero scalars $t_n$ tending to zero, the distribution
$v^{-1}N.\mathrm{integral}$ satisfies `OrbitPatch` at $x$ for the cells
$x+t_nP$, with dimension $\mathrm{rank}(d)$ and scale `dilationRadius` of
$t_n$. Thus a single frame condition supplies the normalized patch even when
the two lattices differ. For group measure agreeing with $dy$ in the chart,
the original distribution already has this normalization.
