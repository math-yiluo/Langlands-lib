# The module of a Weil extension

A `WeilPresentation` gives a group homomorphism $\pi:W\to G$ with a
section $s$ satisfying $s(1)=1$, a surjection $q:\ker\pi\to A$ to an
abelian group and endomorphisms of $A$ realizing conjugation by $W$.
For finite $G$, `moduleRep` constructs an integral representation on
\[
  B=A\oplus I_G, \qquad I_G=\{d:G\to\mathbb Z\mid \sum_g d(g)=0\}.
\]
We write $A$ additively in $B$. In the application, $G$ is a finite
Galois quotient of a local Weil group and $q$ is reciprocity on its
kernel. The construction here needs only the indicated group data.

The actual crossed homomorphism `u` is
\[
  u(w)=\big(q(w s(\pi w)^{-1}),\ e_{\pi w}-e_1\big)
\]
with $e_g$ the indicator of $g$. Its image generates $B$. Indeed,
`u_ker` gives the first factor by surjectivity and `u_s` gives all
$(0,e_g-e_1)$. The zero sum condition gives the expansion of any $d$
as $\sum_g d(g)(e_g-e_1)$, proved in `sum_delta`.

The construction follows directly from the universal property of these
coordinates. Suppose $f:W\to C$ takes $1$ to zero and satisfies
$f(kw)=\beta(q(k))+f(w)$ for $k\in\ker\pi$, with $\beta:A\to C$ an
additive homomorphism and $C$ abelian. Then `lift` sends $(a,d)$ to
$\beta(a)+\sum_g d(g) f(s(g))$. It takes $u(w)$ to $f(w)$ by the
section decomposition of $w$ (`lift_u`). Generation gives uniqueness
(`hom_ext`).

Apply this construction to $v\mapsto u(wv)-u(w)$. Equivariance of $q$
gives the kernel relation, and multiplying $w$ on the left by a kernel
element leaves the resulting map unchanged. Checking on $u(v)$ gives
the action law. Thus `crossed` gives $u(wv)=u(w)+\pi(w)u(v)$.
On the subgroup $A$ the action is the supplied conjugation, by
`action_inl`. On the quotient $I_G$ it sends $d(i)$ to $d(g^{-1}i)$,
by `action_snd`. The integral scalar ring is `Tate.IntegralScalar`.
