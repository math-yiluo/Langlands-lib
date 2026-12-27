# Untwisting a quasi-split inner twist

`InnerUntwistingStatement` states Mœglin–Waldspurger, volume I,
III.2.3, proposition (i)–(viii), p. 325, for a finite extension
$F$ of $\mathbf Q_p$. The field is represented by `PadicField p`.
This is the non-archimedean case of the range of fields specified
in III.2.2, p. 322.

## The base-point chart

Let $G$ be quasi-split connected reductive and $m:G\to A$ its
adjoint quotient. Fix a rational point $\gamma_0$ of the twisted
space. The left torsor chart sends $x$ to $x\gamma_0$. For an
inner twist the automorphism at $\gamma_0$ is given by a rational
adjoint element $a\in A(F)$, and the chart carries the two actions
to
$$
(g,x,y)\longmapsto g x\,\operatorname{Ad}(a)y .
$$
The statement uses these coordinates from the outset, quantifying
over every such $a$. It does not require $a$ to lift to $G(F)$.
`IsAdjointQuotient.innerAction` is the algebraic action on $G$.
The point $a$ is the element implementing the inner automorphism
in this chart, distinct from the cohomology class of a triplet.
No test functions, characters or measures enter the proposition.

## The assertion

The base scheme $R$ is $\operatorname{Spec} F$ presented by the
self-algebra. A proof of terminality `hR` supplies the structure
map of each test scheme to $R$.

* Conditions (i)–(iii) give a quasi-split connected reductive $H$,
  a torus $D$ and a point $d\in D(F)$.
* In (iv)–(vi), $i:G\to H$ is a closed embedding with normal
  image. The group homomorphism $q:H\to D$ is flat, surjective and
  locally of finite presentation with full kernel $i(G)$.
* In (vii) the square formed by $j:G\to H$, the structure map,
  $q$ and $d$ is a pullback in schemes over $F$. Thus $j$ identifies
  the twisted space in its chosen chart with $H_d$. The identity
  $j(g x\,\operatorname{Ad}(a)y)=i(g)j(x)i(y)$ holds on all test
  schemes.
* In (viii) the map $H(F)\to D(F)$ is surjective. Each $u\in D(F)$
  equals $q(z)d^n$ for $n\in\mathbf Z$ and $z\in Z(H)(F)$.
  The centre is the all-test centre functor. This gives the stated
  generation since $D$ is commutative.
