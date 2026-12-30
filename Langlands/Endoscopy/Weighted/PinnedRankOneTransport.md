# Simple lifts under a homomorphism of pinned groups matching two simple roots

Let $A:G'\to G$ be a homomorphism of split groups over a field $k$ with pinnings
$p'$ and $q$, and let $m'$, $m$ be Kostant root maps with unit coefficients for
the two pinnings. The assumptions are as follows.

- On the pinned tori, $A$ is an isomorphism $\Phi$ (`hA`).
- $\Phi$ pulls the simple root $i$ of $q$ back to the simple root $j$ of $p'$
  (`hroot`).
- The differential of $A$ sends the pinned vector $e'_j$ to $c\,e_i$ for a unit
  $c\in k^\times$ (`hc`).
- $k$ contains an element $y$ with $y\ne0$ and $1+y\ne0$ (`hE`).

The module shows that $A$ carries the rank-one data of $j$ to that of $i$,
rescaled by $c$.

- `comp_eq_scaleHom` gives $A\circ m'_{+,j}=m_{+,i}(c\,\cdot)$ and
  $A\circ m'_{-,j}=m_{-,i}(c^{-1}\cdot)$.
- By `weylPoint_comp_eq`, $A$ sends the Weyl point
  $y'(-1)\,x'(1)\,y'(-1)$ of $j$ to $i^\vee(c)$ times the Weyl point of $i$.
- By `cocharacterPointAt_comp_eq`, on points over any test scheme, $A$ carries
  the value of the coroot $j^\vee$ at a unit to the value of $i^\vee$ at the
  same unit.

## Rank-one identities

On scalar points `rootPoint_mul_rootPoint` gives the defining relation
$x(a)\,y(b)=y(b/v)\,\alpha^\vee(v)\,x(a/v)$ when $v=1+ab$ is a unit.
`triple` is a group-theoretic computation. Its inputs are this relation,
additivity of the negative map, and the rule
$D(v)\,y(-1)\,D(v)^{-1}=y(-v^{-2})$. From these it rewrites
$y(-v^{-1})\,x(v)\,y(-v^{-1})$ as $D(v)$ times $y(-1)\,x(1)\,y(-1)$.
`scaled_weylPoint` applies it with $D=\alpha^\vee$. The conjugation rule comes
from the weight $-\alpha$ of the negative root map and
$\langle\alpha,\alpha^\vee\rangle=2$.

## Proofs

`isTorusEquivariant_comp` and `isTorusEquivariant_of_iso` show that
$A\circ m'_{\pm,j}$ is equivariant for the torus of $q$ with weight
$\pm\alpha_i$. `pos_represents` and `neg_represents` show that the Kostant maps
of $i$ represent the root subgroups of $\pm\alpha_i$. The negative case needs
`hE`. By `Facet.exists_eq_scaleHom_comp_of_factor`, the maps $A\circ m'_{\pm,j}$ are
scalings $m_{+,i}(l\,\cdot)$ and $m_{-,i}(l_2\,\cdot)$. Comparing differentials
at the standard tangent vector gives $l=c$.

To determine $l_2$, observe that the image under $A$ of the Weyl point of $j$ normalizes the torus of
$q$ (`isNormalizingPoint_of_square`). Expanded through the two scalings, it is
the product $y(-l_2)\,x(c)\,y(-l_2)$. By `scaled_weylPoint` at $v=c$, the word
$y(-c^{-1})\,x(c)\,y(-c^{-1})$ is a torus point times a normalizing point, so it
normalizes the torus as well. Opposite factor pairs around the nontrivial root
element $x(c)$ are unique (`RelativeRoot.IsOppositeFactorPair.eq`), so
$l_2=c^{-1}$.

`weylPoint_comp_eq` follows by substituting the two scalings into the Weyl point
and applying `scaled_weylPoint`. For `cocharacterPointAt_comp_eq`, apply $A$ to
the rank-one relation for $j$ with $a=1$ and $b=v-1$. Rewrite the image with the
scalings, and compare with the rank-one relation for $i$ at $a=c$ and
$b=c^{-1}(v-1)$. The outer root factors cancel and leave the coroot values.
