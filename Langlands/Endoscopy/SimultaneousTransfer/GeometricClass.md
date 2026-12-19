# Rational points of geometric twisted conjugacy classes

Let $F$ be a field, $G$ a group scheme over $F$, $\theta$ an automorphism of
$G$ and $p\in G(F)$. As in [AlgebraicOrbit](AlgebraicOrbit.md), the twisted
space is identified with $G(F)$ by `rationalTwist`, so that $x\in G(F)$ acts
on $p$ by twisted conjugation $p\mapsto x^{-1}p\,\theta(x)$
(`TwistedSpace.conj`). Write $\bar F$ for the algebraic closure
`AlgebraicClosure F`, $G_{\bar F}$ for the base change along
`toAlgebraicClosure F` and $\bar y\in G(\bar F)$ for the image of a rational
point $y$ under `GaloisPointComparison.rationalExtend`.

## The geometric class

`geometricClass θ p` is the set of $y\in G(F)$ such that
$$\bar y = g^{-1}\,\bar p\,\theta_{\bar F}(g)\quad\text{for some } g\in G(\bar F),$$
where $\theta_{\bar F}$ is the base change of $\theta$ and the right-hand side is
twisted conjugation in `rationalTwist` of $\theta_{\bar F}$. In other words it
is the set of rational points of the orbit of $\bar p$ under twisted
conjugation by $G_{\bar F}$. It contains the rational twisted class
$\{x^{-1}p\,\theta(x) : x\in G(F)\}$ of $p$.

## Closedness of the geometric class

`GeometricClassClosedStatement` concerns a nonarchimedean local field $F$ of
characteristic zero (with the topology on $G(F)$ from `PointInstances`), an
affine connected reductive $G$ locally of finite type, an automorphism
$\theta$ with `FiniteGeometricOuterOrder θ`, and a point $p$ with
`TwistedSemisimple θ p`, that is, $\operatorname{Int}(p)\circ\theta$ preserves
a Borel pair of $G_{\bar F}$. It asserts that `geometricClass θ p` is closed in
$G(F)$.

The mathematical origin is as follows. In Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, I.1.3, p. 5, an element preserving a
Borel pair is called semisimple; they note that "quasi-semisimple" is the more
correct term and that the qualifier can be dropped once $\theta^*$ has finite
order. For such elements the geometric twisted class is Zariski closed in
$G_{\bar F}$. This is the twisted form of Springer–Steinberg, *Conjugacy
classes*, II.3.6, p. 196 (in a semisimple group a conjugacy class is closed if
and only if it is semisimple; see also the remark II.3.8 on connected groups).
The class of a rational point is stable under $\operatorname{Gal}(\bar F/F)$, so
its rational points are cut out by polynomial equations over $F$ and form a
closed subset of $G(F)$ for the topology of the local field. The Lean
statement records only this consequence on rational points.

## Openness of rational classes

`RationalClassOpenStatement` concerns a nonarchimedean local field of
characteristic zero, an affine connected reductive $G$ locally of finite type,
an arbitrary automorphism $\theta$ and an arbitrary $p\in G(F)$. It asserts
that there is an open $U\subseteq G(F)$ with
$$U\cap \texttt{geometricClass}\ \theta\ p=\{x^{-1}p\,\theta(x) : x\in G(F)\}.$$
That is, the rational twisted class is relatively open in the rational points
of the geometric class. Since it is stated for all $p$, it also gives that this
geometric class contains the rational class.

This is a special case of Platonov–Rapinchuk–Rapinchuk, *Algebraic Groups and
Number Theory*, vol. I, 2nd ed., Corollary 3.9, p. 133. There $K$ is a local
field of characteristic zero, a connected algebraic $K$-group acts on a
$K$-variety $X$, $x\in X_K$ and $Y$ is the Zariski closure of the orbit $Gx$.
The corollary says that $Fx$ is open in $Y_K$ for every open $F\subseteq G_K$.
Apply it to the action of $G$ on itself by twisted conjugation, with
$x=p$ and $F=G(F)$. The rational points of the geometric class lie in $Y_K$
and contain the rational orbit, so they meet a suitable open subset of
$G(F)$ exactly in that orbit.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
  tordue*, vol. 1, Progress in Mathematics 316, Birkhäuser, 2016, I.1.3, p. 5
  (`moeglin-waldspurger-2016-twisted-stabilization-1`).
- T. A. Springer and R. Steinberg, *Conjugacy classes*, in Seminar on
  Algebraic Groups and Related Finite Groups, Lecture Notes in Mathematics
  131, 1970, II.3.6–3.8, pp. 196–197
  (`springer-steinberg-1970-conjugacy-classes`).
- V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number
  Theory*, vol. I, 2nd ed., Cambridge University Press, 2023, Corollary 3.9,
  p. 133 (`platonov-rapinchuk-rapinchuk-2023-algebraic-groups-number-theory-1`).

This file states the two inputs and does not prove them.
