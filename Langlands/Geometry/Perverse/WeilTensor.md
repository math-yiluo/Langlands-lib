# Derived tensor and internal Hom for Weil complexes

Let $X$ be separated of finite type over a finite field $k$ and take
$\overline{\mathbf Q}_\ell$ coefficients with $\ell$ invertible in $k$.
`Langlands.Geometry.Perverse.weilTensor` uses the native derived tensor
of the Weil complexes on $X$. The internal Hom `weilHom` uses the derived
internal Hom of pro-étale Weil sheaves, restricted by
`WeilComplex.objectProperty_derivedHom`.

`Langlands.Geometry.Perverse.WeilTensorStatement` gives isomorphisms
in the category of Weil complexes
$$
 K\otimes^L M \simeq M\otimes^L K,\qquad
 D(K\otimes^L M)\simeq R\mathcal Hom(K,D M).
$$
For each fixed $M$ it also gives a triangulated functor with values
isomorphic object by object to $K\otimes^L M$. The statement only
requires objectwise identifications. If $F,G$ are Weil sheaves and $F$
is lisse, it identifies $F[0]\otimes^L G[0]$ with the degree-zero
complex of `WeilSheaf.tensorObj`, defined as $\mathcal Hom(F^\vee,G)$.

These are formal comparisons for the chosen constructions of tensor
and duality. They allow the tensor and internal Hom weight estimates
of Beilinson, Bernstein and Deligne, *Faisceaux pervers*, Astérisque 100
(1982), §5.1.14, to be approached using sheaf filtrations and ordinary
truncation triangles. The statement itself concerns the underlying
operations and does not impose weight hypotheses.
