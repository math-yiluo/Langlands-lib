# Finite fibres of restriction in two-term cohomology

`EllipticFiniteness.finite_fibre` is an algebraic lemma for the finiteness
argument following (1) in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.7.5. It gives a direct normalization of the
differences of classes in one fibre.

Let $q:W\to\Gamma$ be onto with $\Gamma$ finite, and let $d:A\to B$ be
the equivariant differential of `WeilLocalization.Terms`. Put
$k=|\Gamma|$ and $n=km$. Assume that for every $b\in B$ there is a
$\Gamma$-fixed $c\in A$ with $d(c)=N_\Gamma(b)^m$, that the $n$-th
power map on $A$ is onto, and that $A[n]$ and $B[n]$ are finite.

Choose a representative $x$ of a reference class and a representative
$y$ of each class with the same restriction to $\ker q$. The ratio of
the first components is constant on the fibres of $q$ by the cocycle
law. Evaluating it on a section gives a cocycle $r$ on $\Gamma$.
Write $b=y.b/x.b$ for the ratio in the second term and $P=\prod_g r(g)$.
Multiplying the cocycle law and the compatibility equation gives

$$
 P=r(g)^k\,g(P),\qquad N_\Gamma(b)=b^k d(P).
$$

Choose $c$ as above and $t\in A$ with $t^n=c/P^m$. The two identities
show that $r(g)/(g(t)/t)$ belongs to $A[n]$ and $b/d(t)$ belongs to
$B[n]$. These choices give a map of the fibre into
$A[n]^\Gamma\times B[n]$, where the exponent denotes the set of all
functions on $\Gamma$. If the coordinates agree for two classes, the
ratio of their chosen $t$'s realizes the equivalence of their
representatives on all of $W$. The map is therefore injective, proving
finiteness.
