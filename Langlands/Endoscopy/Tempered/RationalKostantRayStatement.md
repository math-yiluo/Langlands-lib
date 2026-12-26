# Contraction of a rational Kostant slice

`Langlands.Endoscopy.Tempered.RationalKostantRayStatement` is a derived
geometric step in the comparison of regular nilpotent terms in AGIKMS,
arXiv:2410.13504v3, Appendix D.4, pp. 188–189. It specializes the contracting
square action on a pinned Kostant slice to the rational Lie algebra.

Let $K/F$ be Galois, $F$ a topological field in the sense that the ring
operations are continuous, and $M/F$ an affine group scheme locally of finite
type. Suppose $M_K$ carries a Galois-stable pinning $P$ with affine torus
and $K$ has good characteristic for its base. Write $V$ for the rational
Lie algebra and $J$ for scalar extension followed by identification with
the Lie algebra of $M_K$ at $K$.

There is a unique $x\in V$ mapping to the principal lowering vector of $P$.
There is a family $\alpha:F^\times\to M(F)$ such that for every topological
$F$-vector space topology on $V$, every $s\in F^\times$ with $s^{2n}\to 0$,
and every $y\in V$ with $Jy$ in the pinned Kostant slice,
$$s^{2n}\operatorname{Ad}(\alpha(s^n))y\longrightarrow x.$$

Suppose the rational translates of representatives $X_i$ cover the fiber
of a map $\chi$ through $y$. If $i_0$ is the unique index for which $x$ is
in the closure of the union of all $s^{2n}\operatorname{Ad}(M(F))X_i$ for
$n\geq 0$, then some $g\in M(F)$ satisfies $\operatorname{Ad}(g)X_{i_0}=y$.
The assertion takes the slice point, coverage and incidence criterion as
inputs. It needs no topology on $K$.
