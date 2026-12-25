# Assembly of proper products and Levi parameters: proof

`Langlands.Stabilization.Global.heckeBlocks` proves
[`HeckeBlocksStatement`](HeckeBlocks.md). Fix an ambient `HeckeParameter` $P$
of degree $N$ over $K$ with base field $F$, satisfying `P.Separates`, together
with a radius $t$ and a class $c$. The first conclusion, which identifies the
two labels of an ambient parameter from its coordinates and polynomials, is
the only step that uses `P.Separates`. The other three conclusions follow from
it by additivity of the block formulas in the block sum.

## The labels of an ambient parameter

Let $\psi$ be an ambient parameter, an element of `LinearParameters A N`.

**The radius** (`radius_arch`). At an embedding index $j$, `P.arch ψ.val.val j`
is by definition `LinearParameters.coordinates` of the cuspidal weights at $j$,
and the field `P.shifts` identifies it with the multiset of the shifted
coordinates `shifted (P.weight ψ j) i`, $i\in\{0,\dots,N-1\}$. The shift
$\tfrac{N-1}{2}-i$ is real, so the imaginary part of a shifted coordinate is
the imaginary part of the weight coordinate (`im_shifted`). The same holds for
the coordinates written in `imaginaryInfinitesimalNorm` (`im_weight_shift`).
After rewriting sums over `Finset.univ.val.map` as finite sums
(`Finset.sum_map_val`), the mean and the sum of squares in
`HeckeParameter.radius` are those of `imaginaryInfinitesimalNorm K N (P.weight ψ)`.
Both definitions use the instance `Fintype.ofFinite` on the embedding indices.
Hence the radius of `P.arch ψ.val.val` is `P.t ψ`.

**The polynomials** (`poly_eq`). `P.poly ψ.val.val w` is by definition
`LinearParameters.polynomial (P.finite w) (Ideal.absNorm w.asIdeal) ψ`, the
polynomial in the field `P.satake`.

**The comparison** (`reads_iff`). By the radius computation, the first
condition of `P.Reads t c (P.arch ψ.val.val) (P.poly ψ.val.val)` is
$t(\psi)=t$. It remains to show that the second condition is equivalent to
$c(\psi)=c$.

- If $c(\psi)=c$, take the level `P.bad ψ` and the family `P.family ψ`, whose
  class is `P.c ψ` by definition. The field `P.satake` gives the required
  polynomial at every place outside `P.bad ψ`, every place $w$ above it and
  every lift of the value. So the condition holds at all places, and in
  particular at almost all.
- Conversely, let $S$ be a finite set of places and $b$ an element of
  `CAAt` at level $S$ with class $c$, such that the polynomial identity holds
  for almost every $v$. The class `classOf` of a family is its image in
  `HeckeClass`, the quotient by `almostEqual`. By `Subtype.ext` and
  `Quotient.sound` it suffices to show that for almost every $v$ the values of
  `P.family ψ` and of $b$ at $v$ agree whenever both are defined. Take $v$ in
  the intersection of the cofinite set of `P.Separates` with the cofinite set
  of the hypothesis, and suppose $v\notin$ `P.bad ψ` and $v\notin S$. Then $v$
  is outside the bad set of the spectrum, because that set is contained in $S$
  (`Family.good`). Choose lifts $x$ and $y$ of the two values with
  `Quotient.out`. For every place $w$ above $v$, `P.satake` computes the
  characteristic polynomial of the residue-degree power of $x$ on the
  standard summand at $w$ as `P.poly ψ.val.val w`. The hypothesis gives the
  same polynomial for $y$. Separation then shows that $x$ and $y$ have the
  same Frobenius class, that is, the two values agree.

## Additivity of the block formulas

For block sums $s$ and $r$, `P.arch (s + r) j` is the union of `P.arch s j`
and `P.arch r j` (`arch_add`, from `Multiset.add_bind`), and
`P.poly (s + r) w` is the product of `P.poly s w` and `P.poly r w`
(`poly_add`, from `Multiset.map_add` and `Multiset.prod_add`). The degree is
additive (`degree_add`) and preserved by `dual A` (`degree_dual`), since
`dualBlock A` keeps the rank and the Arthur dimension. The map `dual A` is
additive (`dual_add`) and involutive (`dual_dual`), because each `A.dual m` is
involutive (`dualBlock_dualBlock`).

## Products

Suppose `P.ProductBlocks t c s r`. The degrees of $s$ and $r$ are positive with
sum $N$, so each is less than $N$. The sum $s+r$ has degree $N$ and is
self-dual, since $(s+r)^\vee=s^\vee+r^\vee=s+r$. It is therefore the
underlying sum of an ambient parameter $\psi$. By additivity, the local
comparison in `P.ProductBlocks` is
`P.Reads t c (P.arch ψ.val.val) (P.poly ψ.val.val)`. The first conclusion
gives $t(\psi)=t$ and $c(\psi)=c$.

## Levi parameters

Suppose `P.LeviBlocks t c s r`, with $\deg s>0$ and $2\deg s+\deg r=N$. Then
$\deg s<N$ and $\deg r<N$. The sum $x=s+s^\vee+r$ has degree
$2\deg s+\deg r=N$. By involutivity, self-duality of $r$ and commutativity,
$x^\vee=s^\vee+s+r=x$. The residual sum $r$ may be empty, and $s$ need not be
self-dual. So $x$ is the underlying sum of an ambient parameter $\psi$. By
additivity applied twice, the local comparison in `P.LeviBlocks` is
`P.Reads t c (P.arch ψ.val.val) (P.poly ψ.val.val)`, and the first conclusion
gives both labels.

## Outside the simultaneous image

In either pattern the parameter $\psi$ constructed above has $t(\psi)=t$ and
$c(\psi)=c$, so it witnesses `P.Occurs t c`. Hence neither pattern occurs when
`P.Occurs t c` fails.

## Declarations

Public: `Langlands.Stabilization.Global.heckeBlocks`.

Private: `HeckeParameter.im_shifted`, `HeckeParameter.im_weight_shift`,
`HeckeParameter.radius_arch`, `HeckeParameter.poly_eq`,
`HeckeParameter.reads_iff`, `HeckeParameter.arch_add`,
`HeckeParameter.poly_add`, `degree_add`, `degree_dual`, `dual_add`,
`dualBlock_dualBlock`, `dual_dual`.

## Dependencies

- `Langlands.Stabilization.Global.HeckeBlocks` (the statement). Through its
  imports it supplies `Langlands.Stabilization.Global.HeckeParameter`
  (`HeckeParameter`, `LinearParameters`), `Langlands.Stabilization.Global.HeckeClass`
  (`HeckeSpectrum.almostEqual`, `HeckeSpectrum.Family`),
  `Langlands.Stabilization.Global.HeckeDecomposition` (`HeckeSpectrum.classOf`),
  `Langlands.Endoscopy.Parameter.GlobalGL` (block sums, `degree`, `dual`) and
  `Langlands.TraceFormula.NormOneLeviInduction` (`imaginaryInfinitesimalNorm`).
- Mathlib: `Multiset.add_bind`, `Multiset.map_add`, `Multiset.prod_add`,
  `Multiset.sum_add`, `Multiset.map_map`, `Finset.sum_map_val`,
  `Quotient.out_eq`, `Quotient.sound`.
