# From a parabolic product to the spherical product rules

`KPLeviPresentation` describes simultaneous lifts to an ambient group and to each block group from a common group $P$, with a complex weight character $w$. The image of $P$ models a subgroup of a parabolic on which the block representations can be used together. The ambient homomorphism $j$ may have a kernel. Write $K$ for the image of the ambient level splitting.

`IsProduct` prescribes the values

$$
\Phi(j(p)u)=w(p)\prod_i \varphi_i(b_i(p))\qquad(u\in K)
$$

and vanishing outside $j(P)K$. This internal criterion isolates the group calculations needed for the Euler product in `KPLeviEulerProduct`. `Compatible` requires the following properties.

* Above $K$ the block images are central translates of block level elements. Their central characters cancel the weight.
* Individual block level elements lift into $K$ with trivial weight. The ambient centre lifts with the prescribed combined character. Ambient upper unipotents and integral diagonals lift to elements of the corresponding block subgroups with trivial weight.
* A basis translation in the power lattice lifts to the corresponding single block translation, with weight equal to the ratio of the ambient and block lattice moduli.

`Compatible.hasKPLeviProduct` assumes these properties, `IsProduct`, and the right level invariance and central character of each block function. It supplies `CoverSphericalModel.HasKPLeviProduct` for the indicated coordinate bijection. The proof chooses representatives in $P$ on $j(P)K$, taking the identity at the identity, and sets the weight to zero off that set. The level condition makes the formula independent of representatives for every family of block functions with those same right invariance and character properties. The set is stable under left translation by $j(P)$ and right translation by $K$. Thus the single block lifts give the translation rules even after replacing some block functions by semi-spherical ones. When all are semi-spherical, the other lifts give ambient semi-sphericity and the normalized power translation rule.

This is a conditional construction. Identifying a parabolic subgroup and proving the support and evaluation of a given coefficient remain separate hypotheses in this criterion.
