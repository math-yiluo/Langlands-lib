# Bracket surjectivity for a cocharacter with bounded weights

Waldspurger, *Endoscopie et changement de caractéristique*, proof of
Lemme 2.9.2 (pp. 26–27), obtains bracket surjectivity from an
$\mathfrak{sl}_2$ action. The following argument uses the raising
operator on the Lie algebra and only two commutator relations. It adapts
the idea of `Langlands.Algebra.Sl2NormalWeights` to positive characteristic
by keeping track of the integers that must be invertible.

## The linear argument

Let $A,B,H$ act on a vector space over a field of characteristic $p$ with
$AB-BA=H$ and $HA-AH=2A$. Suppose $Hy=iy$ with $i$ a positive integer,
$A^n y=0$, and $i+n\le p$. Then `mem_raise_range_of_order` gives
$y\in\operatorname{im}(A)$.

In fact, induct on $n$ using any $x$ killed by $A^n$ whose class modulo
$\operatorname{im}(A)$ is a nonzero scalar multiple of the class of $y$.
If $n=0$ then $x=0$, which suffices. For $n=m+1$ the identity
`Langlands.Algebra.pow_succ_mul_eq_of_sl2_pair`, together with
$(H-m)A^m=A^m(H+m)$, shows that

$$x'=(m+1)(H+m)x-A B x$$

is killed by $A^m$. Since $H$ preserves the image of $A$, the class
of $x'$ equals $(m+1)(i+m)$ times the class of $x$. Both factors are
positive and less than $p$, so the induction applies. Start with $x=y$.

## Application to the Lie algebra

Let $G$ be affine and locally of finite type over the field, and let $\nu$
be a cocharacter. Assume its adjoint weight spaces in weights $w\ge p$
vanish, $X$ has weight two and $[X,Y]=d\nu(1)$ for some $Y$.
Use the adjoint operators of $X,Y,d\nu(1)$ as $A,B,H$. Jacobi and
the weight formula for the cocharacter differential give the required
relations. On a vector $y$ of weight $0<i<p$, $A^n$ lands in weight
$i+2n$, hence kills $y$ for $n=p-i$. Larger positive weights vanish by
hypothesis. Changing the sign of the preimage gives $[z,X]=y$ in
`bracket_surjective_of_bounded_weights`.

For a grading by $\mu_m$ as in `GradeBracketLift`, suppose $\nu$ comes
from a cocharacter of the connected fixed group and $X,y$ have the same
grade. `grade_bracket_of_bounded_weights` applies `grade_bracket_lift` to
obtain a preimage in its Lie algebra of weight $i-2$ when $i\ge 3$.
There is no weight or grade assumption on $Y$.

At $X=0$, `grade_bracket_for_zero` takes the trivial cocharacter.
All Lie vectors have weight zero by centrality, so independence of
distinct character spaces implies that every higher weight space
vanishes. The zero preimage suffices. For nonzero $X$ the existence of
a cocharacter with the indicated hypotheses is a separate question.
