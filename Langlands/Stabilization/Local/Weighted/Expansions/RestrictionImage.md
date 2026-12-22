# Lifting normalized restrictions to a subsystem

`RestrictionImageStatement` gives a sufficient geometric criterion for the
image and annihilator inclusions of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, II.3.1, printed p. 279. It uses the
filtration of I.4.2, pp. 76–79, and simultaneous restriction as in I.4.3,
pp. 80–81. The criterion uses actual `SourceLevi.constant` on orbital
quotients with fixed measures. In the notation of II.3.1, take $X$ for
$G$ and the source of $Z$ for $G_J$.

Let $P$ be a collection among the finitely many representatives for the
proper Levi spaces of the source of $Z$. Each selected Levi also has an
embedding $B_p$ in $X$. Suppose the following hold.

* Use `DescentLaws` for the normalized constant terms and coherent orbital
  measures on both sources. On the subsystem assume `SourceGerms`, the
  local extension condition for invariant cuspidal classes in I.4.2, with
  a zero-dimensional parameter space.
* The Weyl symmetries used for these selected representatives come from
  the rational normalizer actions in the subsystem. For each subsystem
  normalizer element at $p$, one in $X$ induces the same map of the
  twisted Levi and has the same character value. This records the action
  comparison with the character factor included.
* For each further Levi of $p$ in the tower there is a direct embedding
  in $X$ nested with $B_p$. At each common regular point for this direct
  embedding, the intermediate point is regular for the subsystem embedding
  at $p$ as well. Its two images come by rational conjugation from a
  common regular point on some $r\in P$ of strictly higher degree, with
  equal character values on the conjugating elements. Both the conjugators
  and $r$ may depend on the point. The convention for an orbital row
  moved by $g$ is multiplication by $\omega(g)^{-1}$.

Then for each test class on $X$ there is **one** class on the subsystem
with the same restrictions at all $p\in P$. In particular

$$
\operatorname{im}(\operatorname{res}^X_p)\subseteq
\operatorname{im}(\operatorname{res}^{Z.X}_p),\qquad
\operatorname{Ann}^{Z.X}_p\subseteq \operatorname{Ann}^X_p.
$$

The second inclusion holds on `geometricAt` for every filter on the Levi
indices, hence also at a semisimple class. Verification of the geometric
criterion for the pair of groups attached to a lattice class lies outside
this statement.
