# Ground field and split forms of the norm constraints

This is a comparison of the coordinate models used in the non-archimedean
construction of Mœglin–Waldspurger, volume I, III.2.2 (2)–(3), pp. 323–324.
The rank-one norm is taken on the restriction of scalars of the
multiplicative group. Over a $K$-algebra $R$ its argument is a unit of
$L\otimes_K R$ and its value is the determinant norm over $R$.

Let $K$ have characteristic zero. Take a finite coordinate set $I$,
a natural number $N$, a finite block set $J$ and finite extensions
$E_{jm}\subset\overline K$ indexed by $j\in J$ and $m:I\to\mathbb Z/N$.
`NormRows.Points` is the iterated pullback for the equations
$$
 i(t)=\prod_j x_j,\qquad
 \varphi(x_j)_m=\operatorname{Nm}_{E_{jm}\otimes_K R/R}(y_{jm}).
$$
Here $i:T\to (R^\times)^I$ is a homomorphism on a commutative group,
$x_j\in(R^\times)^I$, and $\varphi$ is a homomorphism to the group of
rows of units. The constructions `row`, `product` and `pull` first form
the simultaneous row maps, multiply the projections of their pullbacks
and then pull back the product along $i$. `tensorUnitGroup` supplies the
commutative group structure on units in this notation.

`NormBaseChangeStatement` gives two multiplicative equivalences.

* Over $K$ with the monomials `monomialRows`, the target is exactly the
  pullback of `normBlockProduct` used to calculate the rational image.
  `ground` uses $E_{jm}\otimes_K K\simeq E_{jm}$.
* For every $\overline K$-algebra $R$ with compatible $K$-algebra structure,
  the target is `SplitNorm.solutions`, with embedding sets `Emb` given by
  the $K$-embeddings of $E_{jm}$ into $\overline K$. The map `coords` uses
  the separable tensor decomposition into copies of $R$. This part allows
  arbitrary row homomorphisms.

Both maps fix $t$ and $x_j$ and specify the image of every $y_{jm}$.
These are comparisons on coefficient algebras. The split kernel calculation
itself is in `SplitNormKernelStatement`.
