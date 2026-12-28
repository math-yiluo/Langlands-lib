# A rational Levi for the commutant of a matrix cocharacter

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.3, p. 60, (1) and the following paragraph, identify
$\widehat M'$ as a Levi of $\widehat G'$ and use a compatible pinned
action to realize $M'$ as a Levi over $F$.
`Langlands.Endoscopy.MW.MatrixLeviStatement` gives this rational group
construction for a commutant defined by one cocharacter.

`PinnedMatrixModel` relates a pinned group to a subgroup
$C\subset\mathrm{GL}_n(\mathbb C)\times W$ and a Galois projection $q$.
It requires a closed representation of the canonical complex dual
whose image on complex points is the kernel of $C\to W$, and a lift
in $C$ of each $w$ implementing the pinned action of $q(w)$. It also
requires `IsDualGroupData` for the restriction of this representation
to the canonical dual torus, with some system of root homomorphisms.

Let $p$ have a rational splitting over a characteristic-zero field $F$,
with pinning over its algebraic closure. Let $q$ be a homomorphism from
$W$ with dense image in the absolute Galois group. Suppose the matrix
extension $L$ realizes the pinned dual action of $p$ through $q$.
Take a matrix cocharacter $i$ with complex point image in the kernel
of $L\to W$, and set
$$
C=\{(g,w)\in L:g\,i(t)=i(t)\,g\text{ for all }t\in\mathbb C^\times\}.
$$
Assume $C\to W$ is surjective. Then its kernel is connected, and the
following objects exist together.

* A pinned matrix model $R$ for $L$ carries the dual cocharacter of
  a dominant star-fixed weight $x$ to $i$. A dominant star-fixed
  cocharacter $\nu$ of the original group satisfies
  $\langle x,\alpha^\vee\rangle=0$ exactly when
  $\langle\alpha,\nu\rangle=0$ for each absolute root $\alpha$.
* A Levi space for the identity twist with origin $1$ has quasi-split
  Levi group $M$ with rational splitting. Its inclusion is the one from
  a standard face $f$ for $\nu$. Its parabolic represents the dynamic
  parabolic of the descended cocharacter.
* A closed embedding $j$ of the canonical dual of $M$ represents the
  full centralizer of the dual cocharacter of $x$. The restriction
  $R\circ j$ is a pinned matrix model for $C$. On complex dual torus
  points $j$ acts by precomposition with the inverse of the cocharacter
  map of $f$.

This statement treats the underlying rational group and its parabolic.
The identification of twisted spaces requires the additional central
torsor comparison.
