# Subgroup averages on smooth representations

In `Langlands.Parahoric.Coefficients`, let $k$ be a field in universe $v$
and $G$ a group in universe $u$. The category `S k G` is
`SmoothRep.{v,u,max u v} k G`. This carrier universe accommodates $k$ itself
and is closed under forming functions on $G$ with values in a carrier.

Suppose $G$ is profinite and `hG : Compact.InvertibleProOrder k G`, so the
order of each finite continuous quotient is a unit in $k$. For a subgroup
$A$ and $N$ in `S k G`, `avg hG N A` is `Compact.normalizedAverage` over
$\overline A$. This subgroup is compact and inherits invertible pro-order
by `InvertibleProOrder.subgroup`. For closed $A$, `avg_closed` removes the
closure. For finite $A$, `avg_finite` gives $|A|^{-1}\sum_{a\in A}\rho(a)$.

The use of closure permits the subgroups in `Parahoric.Pair` to be arbitrary.
Indeed, if $g\in\overline A$ and $J$ is an open subgroup fixing $x$, then
$gJ$ meets $A$, so $gx=ax$ for some $a\in A$. Thus a linear map constant
on $Ax$ has the same value on the average of $x$ (`map_avg_const`). The
ambient smooth orbit is finite by compactness (`finiteOrbit`).

The operator fixes $A$-invariants, has image exactly those invariants and
absorbs a smaller subgroup average on either side. It commutes with the
normalizer and with intertwiners. More generally `avg_transport` moves it
through a linear map equivariant along $q:G\to H$ when $q(A)=D$, using
constancy after averaging over $D$ and $D$-invariance of the transported
average. If every element of $C$ is a product $ab$ with $a\in A,b\in B$,
then $e_A e_C e_B=e_A e_B$ by constancy. When $A,B\le C$ this gives
$e_A e_B=e_C$ by absorption (`avg_insert`, `avg_product`).

These lemmas adapt the subgroup operations of
`Langlands.Representation.Parahoric.Average` to the normalized finite-orbit
construction of `Langlands.Representation.Compact.NormalizedAverage`.
They implement the averaging operators used in Dat, *Finitude pour les
représentations lisses de groupes p-adiques*, arXiv:math/0607405v1,
§2.5, pp. 6–7, in the field setting above. The closure and transport
arguments are direct consequences of smoothness and the averaging laws.
