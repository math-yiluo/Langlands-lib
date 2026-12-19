# Evaluating a translated dual lattice on a regular orbit

`OrbitCellStatement` isolates the geometry and volume calculation used
to read a regular term of a character expansion from compact tests.
The model is S. Varma, *On a result of Moeglin and Waldspurger in residual
characteristic 2*, Remark 2 and Lemma 3, PDF p. 6, and Lemma 7, PDF p. 14.
This calculation concerns the regular Whittaker coefficient used in
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, Appendix D.4, pp. 188–189.

Let $Y$ be a finite-dimensional space over a nonarchimedean local field
$F$, with its module topology. Take a nontrivial unitary additive character
$\psi$ and a symmetric nondegenerate form $\beta$. For a compact open additive
subgroup $L$ of $Y$, use the annihilator $L^\perp$ for the bicharacter
$(u,v)\mapsto\psi(\beta(u,v))$. Write $tL$ for `scaledSubgroup L t`.
Fix $x\in Y$ and a sequence $t_n\in F^\times$ tending to zero. Put

$$
a_n=|t_n|_F,\qquad
P_n=x+t_nL^\perp,\qquad S_n=t_n^{-2}x+(t_n L)^\perp.
$$

The absolute value is the multiplier of additive Haar measure on $F$.
Let $D$ be a distribution on $Y$ homogeneous of dimension $d$ under
square dilations in the convention of `SquareHomogeneous`.

`OrbitPatch G x D d a P` assumes an action of a topological group $G$
and realizes $D$ as integration of a test at $g^{-1}x$ on $H\backslash G$,
where $H$ is the stabilizer of $x$. The quotient measure must satisfy the
integration formula for Borel Haar measures $dg,dh$, with $dh$ also right
invariant. The Borel measurable structures on $H$ and its left quotient
and measurable multiplication on $H$ are included. For some fixed
$m\in\mathbb N$ and all sufficiently large $n$, there must be a compact
open subgroup $K_n$ such that

$$
P_n\cap Gx=K_n x,\qquad
dg(K_n)=a_n^{m+d},\qquad dh(H\cap K_n)=a_n^m.
$$

The lemma takes these local orbit and Haar calculations as hypotheses.
In the nilpotent setting $m$ is the dimension of the centralizer. The
abstract calculation only uses the exponents and the action.

The conclusion first gives that the compact open groups $t_nL$ eventually
lie in any prescribed neighborhood of zero. For all sufficiently large
$n$, every Schwartz–Bruhat test equal pointwise to $\mathbf 1_{S_n}$ has
$D$-value one. For each square-homogeneous distribution $D'$ of any
dimension with $x$ outside its topological support, the same tests have
$D'$-value zero for all sufficiently large $n$. This last threshold can
depend on $D'$.
