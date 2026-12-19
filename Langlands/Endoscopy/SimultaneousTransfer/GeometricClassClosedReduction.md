# Closed geometric twisted classes from Zariski closedness over the algebraic closure

This module proves
`geometricClassClosed_of_twistedClassZariskiClosed`: the statement
`TwistedClassZariskiClosedStatement` of
[TwistedClassZariski](TwistedClassZariski.md) implies
`GeometricClassClosedStatement` of [GeometricClass](GeometricClass.md). The
first is an assertion over algebraically closed fields of characteristic zero
(the twisted class of a quasi-semisimple point is Zariski closed); the second is
its consequence for rational points over a nonarchimedean local field of
characteristic zero. The module does not prove
`TwistedClassZariskiClosedStatement`.

## Closed sets of rational points from closed subsets of the scheme

`isClosed_setOf_rationalPoint_mem`: let $F$ be a topological field in which
points are closed and $X$ an affine scheme over $F$. For a closed subset $W$ of
the underlying space of $X$, the set of $y\in X(F)$ whose underlying point
$y(\mathrm{pt})$ lies in $W$ is closed for `rationalPointTopology`.

Proof. Write $A=\Gamma(X,\mathcal O_X)$ and transport $W$ along
$X\cong\operatorname{Spec}A$ (`Scheme.isoSpec`); the image is closed, hence
equal to the zero locus $V(s)$ of a set $s\subseteq A$
(`PrimeSpectrum.isClosed_iff_zeroLocus`). For $y\in X(F)$ let
$\varphi_y:A\to F$ be its evaluation homomorphism
(`affineSchemePointEquiv`); by `affineSchemePointEquiv_spec`,
$\operatorname{Spec}\varphi_y$ is $y$ followed by $X\cong\operatorname{Spec}A$,
so the image of $y(\mathrm{pt})$ in $\operatorname{Spec}A$ is the prime
$\varphi_y^{-1}(0)$. It lies in $V(s)$ exactly when $\varphi_y(f)=0$ for every
$f\in s$. Hence the set in question is
$\bigcap_{f\in s}\{y : \varphi_y(f)=0\}$. Each map $y\mapsto\varphi_y(f)$ is
continuous (`rationalPointEvaluation`), and $\{0\}$ is closed in $F$, so the
intersection is closed.

## The fibre over a rational point

`eq_rationalExtend_of_fst_eq`: let $L/k$ be a field extension, $G$ a group
scheme over $k$ and $y\in G(k)$. If a point $z$ of
$G_L=G\times_{\operatorname{Spec}k}\operatorname{Spec}L$ maps to $y(\mathrm{pt})$
under the projection to $G$, then $z$ is the underlying point of the extended
point $y_L$ (`GaloisPointComparison.rationalExtend`).

Proof. By `Scheme.Pullback.exists_preimage_pullback` there is a point $w$ of
$P=\operatorname{Spec}k\times_{y,G}G_L$ whose image in $G_L$ is $z$. By the
pasting isomorphism `pullbackRightPullbackFstIso`,
$P\cong\operatorname{Spec}k\times_{\operatorname{Spec}k}\operatorname{Spec}L$
(the composite of $y$ with the structure map of $G$ is the identity), whose
second projection to $\operatorname{Spec}L$ is an isomorphism. So the underlying
space of $P$ is a single point. The point $y_L$ satisfies
$y_L$ followed by $G_L\to G$ equal to $\operatorname{Spec}L\to\operatorname{Spec}k$
followed by $y$ (`GaloisPointComparison.rationalExtend_fst`), so it lifts to a
section $\operatorname{Spec}L\to P$ (`pullback.lift`). Since $P$ has one point,
$w$ is the image of that section, and $z$ is the underlying point of $y_L$.

## The reduction

Let $F$ be a nonarchimedean local field of characteristic zero, $G$, $\theta$
and $p$ as in `GeometricClassClosedStatement`, $\bar F$ the algebraic closure,
$G_{\bar F}$ the base change along `toAlgebraicClosure F`, $\theta_{\bar F}$ the
base change of $\theta$ and $\bar p$ the extension of $p$.

1. $G_{\bar F}$ is affine, its structure map is affine and locally of finite
   type (stability of these properties under base change), and it is connected
   reductive (`IsConnectedReductive.baseChange_toAlgebraicClosure`).
2. The hypothesis `FiniteGeometricOuterOrder θ` is literally the hypothesis on
   powers of $\theta_{\bar F}$ in `TwistedClassZariskiClosedStatement`.
3. `TwistedSemisimple θ p` says that the base change of
   $\operatorname{Int}(p)\circ\theta$ (`adjointAt θ p`) preserves a Borel pair
   of $G_{\bar F}$. That base change is
   $\operatorname{Int}(\bar p)\circ\theta_{\bar F}$: base change carries
   $\operatorname{Int}(p)$ to the inner automorphism of the pulled-back point
   (`baseChange_innerIso_hom`), which is $\bar p$
   (`rationalExtend_eq_baseChangeBasePoint`).
4. `TwistedClassZariskiClosedStatement` gives a closed subset $Z$ of
   $G_{\bar F}$ whose $\bar F$-points are exactly the twisted class
   $\{g^{-1}\bar p\,\theta_{\bar F}(g)\}$.
5. The projection $\pi:G_{\bar F}\to G$ is a base change of
   $\operatorname{Spec}\bar F\to\operatorname{Spec}F$, which is integral
   because $\bar F$ is algebraic over $F$ (`IsIntegralHom.SpecMap_iff`). So
   $\pi$ is integral, hence universally closed, and $\pi(Z)$ is closed in $G$.
6. For $y\in G(F)$, `geometricClass θ p` contains $y$ iff $\bar y$ lies in the
   twisted class of $\bar p$, iff $\bar y(\mathrm{pt})\in Z$. If so, then
   $y(\mathrm{pt})=\pi(\bar y(\mathrm{pt}))\in\pi(Z)$, by
   `GaloisPointComparison.rationalExtend_fst` and because
   $\operatorname{Spec}F$ has one point. Conversely, if
   $y(\mathrm{pt})=\pi(z)$ with $z\in Z$, then $z=\bar y(\mathrm{pt})$ by
   `eq_rationalExtend_of_fst_eq`. So
   `geometricClass θ p` $=\{y : y(\mathrm{pt})\in\pi(Z)\}$, which is closed by
   `isClosed_setOf_rationalPoint_mem` (the topology on $G(F)$ from
   `PointInstances` is `rationalPointTopology`, and a local field is
   Hausdorff).
