# Zariski closedness of quasi-semisimple twisted conjugacy classes

Let $k$ be an algebraically closed field of characteristic zero and $G$ an
affine group scheme over $k$, locally of finite type, which is connected
reductive (`IsConnectedReductive`). Let $\theta$ be an automorphism of $G$ and
$p\in G(k)$. As in [AlgebraicOrbit](AlgebraicOrbit.md), $G(k)$ acts on the
twisted space `rationalTwist θ` by twisted conjugation
$p\mapsto g^{-1}p\,\theta(g)$ (`TwistedSpace.conj`), and
`adjointAt θ p` is the automorphism $\operatorname{Int}(p)\circ\theta$ of $G$.

## The statement

`TwistedClassZariskiClosedStatement` assumes:

- some positive power of $\theta$ is inner: there are $n>0$ and $t\in G(k)$
  with $\theta^n=\operatorname{Int}(t)$ (written as the $n$-fold composite
  of $\theta$ starting from the identity isomorphism);
- $\operatorname{Int}(p)\circ\theta$ preserves a Borel pair: there are a Borel
  pair $(B,T)$ of $G$ (`IsBorelPair i j`) and automorphisms $e$ of $B$ and $d$
  of $T$ with $i\circ e = \operatorname{Int}(p)\circ\theta\circ i$ and
  $j\circ d = \operatorname{Int}(p)\circ\theta\circ j$.

These are the hypotheses `FiniteGeometricOuterOrder θ` and
`TwistedSemisimple θ p` of [Source](Source.md), read over a field that is
already algebraically closed. The conclusion is that there is a closed subset
$Z$ of the underlying topological space of $G$ whose $k$-points are exactly
the twisted class of $p$:
$$y(\mathrm{pt})\in Z\iff y=g^{-1}p\,\theta(g)\text{ for some }g\in G(k),$$
for every $y\in G(k)$, where $y(\mathrm{pt})$ is the image of the closed point
of $\operatorname{Spec}k$ under $y$. Since $k$ is algebraically closed, this
says that the twisted class of $p$ is Zariski closed in $G(k)$.

## Mathematical origin

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.3, p. 5, an element $\gamma$ of a twisted space is called
semisimple when there is a Borel pair of $G$ preserved by
$\operatorname{ad}_\gamma$; they note that "quasi-semisimple" is the more
correct term and that, under the hypothesis that $\theta^*$ has finite order
(imposed from I.1.5 on), the qualifier can be dropped. Here $\theta^*$ is the
automorphism of the based root datum induced by $\theta$; it has finite order
exactly when some positive power of $\theta$ is inner, which is the first
hypothesis above. The statement is the Zariski closedness of the twisted class
of such an element, the input described in [GeometricClass](GeometricClass.md).

In the untwisted case this is Springer–Steinberg, *Conjugacy classes*, II.3.6,
p. 196: in a semisimple group a conjugacy class is closed if and only if it is
semisimple; the remark II.3.8, p. 197, says more generally that in a connected
group any class meeting a Cartan subgroup is closed. Neither source states the
twisted case. It follows from the theory of semisimple classes in the
(non-connected) algebraic group $G\rtimes\langle\theta_0\rangle$ as
follows. Choose $h\in G(k)$ such that $\theta_0=\operatorname{Int}(h)^{-1}
\circ\theta$ preserves a pinning. Some power of $\theta_0$ is inner and
preserves the pinning, hence is trivial, so $\theta_0$ has finite order
$m$. Since $g^{-1}p\,\theta(g)=g^{-1}(ph)\,\theta_0(g)\,h^{-1}$, the
twisted class of $p$ for $\theta$ is the right translate by $h^{-1}$ of the
$G$-conjugacy class of $\gamma=ph\theta_0$ in
$G\rtimes\langle\theta_0\rangle$, and $\operatorname{ad}_\gamma=
\operatorname{Int}(p)\circ\theta$ preserves a Borel pair $(B,T)$. By
Mœglin–Waldspurger I.1.3(1), $\gamma=te$ with $t\in T$ and
$\operatorname{ad}_e$ preserving a pinning of $(B,T)$, so $\gamma^m$ lies in
$T$ and is semisimple; in characteristic zero a unipotent element of finite
order is trivial, so $\gamma$ is semisimple. The conjugacy class of a
semisimple element of a linear algebraic group is closed, and it is a finite
union of $G$-conjugacy classes permuted transitively by
$\langle\theta_0\rangle$, all of the same dimension; the boundary of
one of them would consist of $G$-classes of smaller dimension inside this
finite union, so each $G$-class is closed.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
  tordue*, vol. 1, Progress in Mathematics 316, Birkhäuser, 2016, I.1.3, p. 5
  (`moeglin-waldspurger-2016-twisted-stabilization-1`).
- T. A. Springer and R. Steinberg, *Conjugacy classes*, in Seminar on
  Algebraic Groups and Related Finite Groups, Lecture Notes in Mathematics
  131, 1970, II.3.6–3.8, pp. 196–197
  (`springer-steinberg-1970-conjugacy-classes`).

This file states the theorem and does not prove it.
