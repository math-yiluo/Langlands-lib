# Diagram and dimension of a nontrivial first return

`Langlands.Stabilization.Descent.descentShape` proves
[`DescentShapeStatement`](DescentShape.md). For a finite reduced root datum
connected by chains of nonzero pairings, a nonidentity permutation of the
simple roots preserving all ordered pairings determines one of the following
possibilities. Write $n$ for the number of simple roots and $J$ for the root
index type.

| Diagram | Permutation order | $\#J$ | $\#J+n$ |
| --- | --- | --- | --- |
| $A_{2m}$, $m\ge 1$ | 2 | $2m(2m+1)$ | $(2m+1)^2-1$ |
| $A_{2m-1}$, $m\ge 2$ | 2 | $(2m-1)2m$ | $4m^2-1$ |
| $D_n$, $n\ge 4$ | 2 | $2n(n-1)$ | $n(2n-1)$ |
| $E_6$ | 2 | 72 | 78 |
| $D_4$ | 3 | 24 | 28 |

The source of the dimension comparison is C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016), III.6.1,
printed pp. 377–379, especially cases (6)–(12) on p. 378. The retained PDF
`moeglin-waldspurger-2016-twisted-stabilization-1` has SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
There the automorphism of one factor is the first power of the twist
returning to that factor. The theorem takes the resulting nonidentity
permutation as given. It computes the ambient adjoint dimension for one
factor. The possible subsystems $I(t)$ and the multiplicity of a cycle of
factors lie outside its scope.

## Passing from the root datum to a finite Cartan matrix

Let $C_{ij}=\langle\alpha_i,\alpha_j^\vee\rangle$. The simple roots give
an integral basis of the root span by `RootPairing.Base.toWeightBasisInt`.
For the canonical positive form $B$ on that span, put
$d_j=B(\alpha_j,\alpha_j)$. The identity
$$
C_{ij}d_j=2B(\alpha_i,\alpha_j)
$$
makes $C\operatorname{diag}(d)$ positive definite (`positiveGram`). Applying
this calculation to the dual datum and transposing gives the left scaling
required by `Matrix.IsFiniteCartan`. The other conditions follow from the
Cartan entries of a base. The proof allows central directions in both
ambient lattices.

For indecomposability, a triangular block decomposition would give a
coloring of the base by its two blocks. Vanishing of a pairing in one
order implies vanishing in the other, so differently colored vertices
pair to zero. `constantColor` shows that every such coloring is constant.
Say that a root $r$ lies on side $c$ if it pairs to zero with all simple
coroots of the other color. By induction under negation and simple
reflections, each root $a$ lies on some side $c$ and satisfies
$\langle r,a^\vee\rangle=0$ for every $r$ on the opposite side.
Indeed, reflecting $a$ in a simple root of the opposite color fixes $a$.
For a reflection of color $c$, the added root and coroot terms have
zero pairing across the two sides. This is the reflection formula
`reflPair` and its transpose. Thus a chain of nonzero pairings from a
simple root stays on its side. Every other simple root is reached, and
its self-pairing is two. Both blocks cannot be nonempty.

## Numberings and orders

The nonidentity condition guarantees a nonempty base. Applying
[`finiteCartanClassification`](../../LinearAlgebra/FiniteCartanClassification.md)
gives a numbering by one of the nine irreducible types. Conjugating by
the numbering preserves the permutation order and all ordered entries.
The rigidity theorems in `CartanBNumbering`, `CartanCNumbering`,
`CartanE7Root`, `CartanENumbering`, `CartanF4Root` and `CartanG2Numbering`
exclude $B,C,E_7,E_8,F_4,G_2$, respectively.

In type $A$, the images of consecutive vertices differ by one.
`RootDatumPathWeights.walk_eq_id_or_rev` leaves only reversal for a
nonidentity symmetry, forcing $n\ge 2$. In type $D$ of rank at least five,
`CartanDNumbering.eq_id_or_forkSwap_of_preserves` leaves the exchange of
the fork tips. In $E_6$, `CartanE6Root.eq_id_or_symmetry_of_preserves`
leaves the exchange of the two equal arms. Each exchange squares to the
identity. In $D_4$, the center is fixed, and `orderD4` checks the possible
images of its three leaves by finite enumeration. The square or the cube
is the identity. In each case nonidentity and primality give the exact
order, including both possibilities for $D_4$.

## Counting the roots

For $A$ and $D$, `realization` sends the simple roots to independent
integral vectors $u_i$ with Gram matrix $C$. The resulting linear map on
the integral root span is injective. On this span the functional given by
the $i$-th simple coroot agrees with dot product against $u_i$, since the
two agree on a basis. Thus the images of the roots are closed under
$x\mapsto x-(x\cdot u_i)u_i$ and negation. Conversely, `closedImage` uses
`RootPairing.Base.induction_reflect` for a reduced datum to show that
any set containing the $u_i$ and closed under these operations contains
all the images.

* `countA` uses $u_i=e_i-e_{i+1}$ on $n+1$ coordinates. These vectors form
  the chain subfamily of the independent vectors in
  [`TypeDNumberedLinear`](../../LinearAlgebra/TypeDNumberedLinear.md).
  A reflection swaps adjacent coordinates, preserving the ordered
  differences $e_i-e_j$ for $i\ne j$. All differences occur because the
  adjacent swaps generate the symmetric group, which acts transitively on
  ordered pairs of distinct indices (`movePairs`). The coordinates recover
  the ordered pair, giving $(n+1)^2-(n+1)$ roots.
* `countD` uses the differences along the chain on $n$ coordinates and
  the sum of the last two coordinate vectors. The extra reflection swaps
  the last two coordinates and changes both signs. Thus the signed pairs
  $\pm e_i\pm e_j$ for $i\ne j$ are stable. The chain swaps give every
  difference and every sum, and negation gives the negatives of the sums.
  `vectorD` uses one copy of the ordered pairs for differences and another
  for sums with common sign, positive for increasing pairs and negative
  for decreasing pairs. The nonzero coordinates and their signs recover
  this encoding, giving $2(n^2-n)$ roots.
* For $E_6$ the bijection
  [`CartanE6Root.exists_signedRootEquiv`](../../LinearAlgebra/CartanE6ParabolicRootCounts.md)
  identifies the root indices with `Bool × Fin 36` in the supplied
  numbering.

Adding the number of vertices, splitting the type $A$ rank by parity,
and retaining the order in rank four gives `HasShape` and the claimed
`Shape.dim` for the same shape.
