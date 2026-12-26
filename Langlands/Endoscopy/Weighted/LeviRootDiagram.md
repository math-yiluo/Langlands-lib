# The logarithmic descent diagram of a Levi root arrangement

`LeviRootCoordinates.diagram` constructs the finite diagram for logarithmic
recursion from Euclidean Levi spaces and integral root coordinates. This is a
derived construction for the descent sums of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, II.1.7, pp. 199–203, and II.4.1(1),
p. 301. The independence condition and signs come from II.3.1, p. 276, and
the basis formula of II.3.2, pp. 281–282.

## Input and indices

Let $D$ be `LeviSpaces` on a finite join semilattice with bottom $M$ and top.
`LeviRootCoordinates` requires a `LeviRootRow` for the whole interval and
assumes that joins correspond to intersections of flats. It labels each root
$r$ of that row by coordinates $\chi(r)\in\mathbb Z^I$. An injective real
linear map from $\mathbb R^I$ to the Euclidean space sends these coordinates
to the orthogonal restriction of $r$ to the bottom flat. Its value on an
integral character $\alpha$ is denoted by `vec`.

`characters` keeps the distinct nonzero restrictions. `roots B` keeps those
whose vectors lie in $V_B$, the relative space `D.relative B`. In the diagram
at $R$, the terms are all $M<L\le R$. For each such $L$ the partners are all
$B$ with $D.d(R,L,B)\ne 0$. The multiplier is this very determinant coefficient.

* The root sets are monotone. For $M<B$, represent the flat of $B$ by the
  roots vanishing at a point. Their restrictions lie in $V_B$. If all those
  restrictions were zero, every vector of the bottom flat would satisfy the
  equations defining the flat of $B$. Equality of flats contradicts $M<B$.
* Nonvanishing of the coefficient implies $B\le R$ and disjointness of
  $V_L$ and $V_B$. The real character spans map into the corresponding spaces,
  so injectivity gives the disjointness required by `LogGerm.LeviDiagram`.

## Bases and restriction

For an indexed family from `roots R`, `hasFlats` proves `BasisRestriction.HasFlats`
for every $L$. Choose ambient roots lifting the selected entries and apply
`normalSpan` to realize their span as $V_B$. The full row supplies the index
$B$. Since $V_B\subseteq V_R$, preservation of joins and injectivity of the
relative spaces give $B\le R$.

Given a finite indexed family of nonzero restrictions and scalars $c_i$,
`coefficient` uses `BasisRestriction.basisSum` with $x_i$ the character
vectors and $\rho_i=c_i x_i$. Each basis of $V_B$ selected from the family
contributes its Gram volume for the $\rho_i$ times the product of the signs
of $\langle x_i,\rho_i\rangle$. The selected characters belong to `roots B`
and are independent because their images are independent. Thus each term
supplies a permitted logarithmic monomial, including the empty basis in rank
zero. This construction leaves the root coordinates and the geometric values
of the scalars as inputs.
