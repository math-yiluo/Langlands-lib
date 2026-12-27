# Simultaneous rational image and geometric kernel coordinates

This is the calculation over the splitting field for Mœglin–Waldspurger,
volume I, III.2.2 (2)–(3), pp. 323–324. Write $K$ for the p-adic field
called `F` in Lean. In the application it is MW's $E$. Take a finite set
$I$, an integer $N>0$ and a subgroup $V$ of $(K^\times)^I$ containing
all $N$th powers.

`NormCoordinatesStatement` constructs a nonempty finite set of blocks $J$
and a finite abelian extension $E_{jm}/K$ in $\overline K$ for each block
and row $m:I\to\mathbb Z/N$. In every coefficient ring $R$, use the
same monomial map `monomials` with exponents the least nonnegative
representatives. For an abelian group $T$ and $i:T\to(R^\times)^I$,
`projection` is the projection to $T$ from the tensor equations of
`NormBaseChange` with this monomial map.

* Over $K$ its image is $i^{-1}(V)$ for every $i$. In particular the
  identity map gives $V$ itself.
* Over every $\overline K$-algebra with compatible $K$-algebra structure,
  the homomorphism `chart` is bijective. It records $t$, the $x_j$ for
  $j\ne j_0$, and all embedding coordinates of each tensor unit except
  that corresponding to the inclusion $E_{jm}\hookrightarrow\overline K$.
  The target is $T$ times a product of copies of $R^\times$ on the finite
  index set `Index`. On the kernel only the latter coordinates remain.
  The Laurent group scheme on this index set over $\overline K$ is connected.

These conclusions use one and the same system of equations. The assertions
are on coefficient algebras, with the base group supplied at each algebra.
They do not include descent of an arbitrary input group or restriction of
scalars from $K$ to MW's ground field.
