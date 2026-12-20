# Lifting a vector through an exterior monomial

`Langlands.Algebra.exteriorContraction` proves
[`ExteriorContractionStatement`](ExteriorContraction.md). Let
$E=\bigwedge_F V$, write $e_i$ for the image of the basis vector $b_i$ in
$E$, and write $B_s$ for the ordered basis monomial of $E$ indexed by a
finite subset $s\subseteq I$ (Mathlib's `Module.Basis.ExteriorAlgebra`).
The operators $D_i$ satisfy
$$
D_i(e_j x)+e_j D_i(x)=\delta_{ij}x .
$$

## The singleton monomial

`ExteriorContraction.singleton` shows $B_{\{i\}}=e_i$. The monomial
$B_{\{i\}}$ is the alternating product of the one-element family
$(b_i)$, which is $e_i\cdot 1=e_i$.

## Lifting through a monomial

`ExteriorContraction.lift` shows: if $x\in M$ satisfies $e_j x=0$ for every
$j\in s$, then $x=B_s y$ for some $y\in M$. Neither finiteness of $I$ nor
finite dimensionality of $M$ is used here. The proof is by induction on
$s$.

* For $s=\varnothing$ the monomial $B_\varnothing$ is $1$, so take $y=x$.
* For $s=\{i\}\cup s'$ with $i\notin s'$, put $x'=D_i x$. The relation
  with $j=i$ gives $D_i(e_i x)+e_i x'=x$. Since $e_i x=0$ and $D_i$ is
  linear, this says $e_i x'=x$. For $j\in s'$ we have $j\ne i$ and
  $e_j x=0$, so the relation gives $e_j x'=0$. By induction
  $x'=B_{s'}y'$ for some $y'$. Mathlib's `basis_mul_of_disjoint` gives
  $e_i B_{s'}=B_{\{i\}}B_{s'}=\varepsilon B_s$ with a permutation sign
  $\varepsilon=\pm1$. Then $y=\varepsilon y'$ works, since
  $$
  B_s(\varepsilon y')=(\varepsilon B_s)y'=e_i B_{s'}y'=e_i x'=x .
  $$

## Freeness

`ExteriorContraction.free` proves the first assertion. Let $x\in M$ be
killed by all nonempty monomials $B_s$. In particular it is killed by
every $B_{\{i\}}=e_i$. Then `ExteriorContraction.lift` with $s=I$ writes
$x=B_I y$. This is the hypothesis of
[`exteriorSocle`](ExteriorSocleProof.md), which gives that $M$ is free
over $E$.

## A free algebra with a rank-one multiplication

`ExteriorContraction.rank_one` is stated for any finite dimensional
$F$-algebras $E$ and $R$, with $R$ a free left $E$-module compatible with
the $F$-actions, and an $F$-algebra map $f\colon E\to R$ satisfying
$a\cdot x=f(a)x$. Suppose $f(t)\ne0$ and every $f(t)x$ is an $F$-multiple
of $f(t)$. Then $f$ is bijective.

Choose an $E$-basis $(u_j)_{j\in J}$ of $R$. The $j$-coordinate of
$a u_j$ is $a$. Since $f(t)\ne0$, some coordinate of $f(t)$, say at
$i$, is nonzero; also $t\ne 0$. For each $j$ write
$t u_j=f(t)u_j=c f(t)$ with $c\in F$. Then $c\ne0$, as otherwise
$t u_j=0$ and its $j$-coordinate $t$ would vanish. If $j\ne i$, the
$i$-coordinate of $t u_j$ is $0$, while that of $c f(t)$ is $c$ times a
nonzero element of $E$, which is nonzero. Hence every index equals $i$.

So the $F$-linear map $g\colon E\to R$, $a\mapsto a u_i$, is injective
(read off the $i$-coordinate) and surjective (each $x\in R$ equals
$x_i u_i$ for its $i$-coordinate $x_i$, because there is no other
index). Since $g(a)=f(a)u_i$, the equality $f(a)=f(a')$ implies
$g(a)=g(a')$ and hence $a=a'$, so $f$ is injective. The bijection $g$
shows $\dim_F E=\dim_F R$. An injective $F$-linear map between spaces of
the same finite dimension is surjective.

## The theorem

For the first assertion `exteriorContraction` applies
`ExteriorContraction.free`. For the second, $R$ is made into a left
$E$-module by restriction of scalars along $f$ (`Module.compHom`), so
$a\cdot x=f(a)x$ by definition. The $F$-actions are compatible because
$f(c a)x=c\,(f(a)x)$. The hypothesis on $R$ is then the contraction
relation for this module, so `ExteriorContraction.free` makes $R$ free
over $E$. The algebra $E$ is finite dimensional over $F$, since the
monomials $B_s$ indexed by the subsets of the finite set $I$ form a basis.
`ExteriorContraction.rank_one` with the given $t$ concludes.
