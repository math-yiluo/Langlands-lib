# Proof of pairwise compatibility

`Langlands.Stabilization.Descent.descentArrows` proves
`DescentArrowsStatement`, the local and adelic comparisons of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.7.7(2), pp. 887–888. It compares representatives in each of the
three local diagrams and then compares the adelic classes entry by entry.

## The fixed element calculation

The private lemma `killsFixed` shows that for $c\in U^0$ the element
$n(\mathrm{sharp}^0(\mathrm{inc}^0(c)))$ of $T$ is trivial. Apply the
injection $\iota$. The field `twist` gives $x/\theta(x)$ for
$x=\mathrm{inc}^0(c)$, and the field `fixed` gives $\theta(x)=x$, so the
image is one.

## Local comparison

The private lemma `localComparison` proves `DescentSquare.Commutes`. Each
class in degree-zero continuous hypercohomology is lifted to a continuous
total cocycle by surjectivity of the quotient map. Both routes then send
the cocycle to cocycles of `target`, and it suffices to show that the two
image cocycles are equal. Their degree $-2$ components agree since `target`
has trivial degree $-2$ group.

- From $U$: the degree $-1$ cochains agree pointwise by `squareB`. The
  degree zero components are $1$ along the path through `first` and
  $n(\mathrm{sharp}^0(\mathrm{inc}^0(c)))$ along the path through $X$. They
  agree by `killsFixed`.
- From $V$: the degree $-1$ cochains agree by definition, both being
  `incSharp.b` applied to the given cochain. The degree zero components
  are $1$ and $n(\mathrm{incSharp}^0(c'))$. Write $c'=\mathrm{proj}^0(c)$
  using `onto`. Then `squareC` rewrites $\mathrm{incSharp}^0(c')$ as
  $\mathrm{sharp}^0(\mathrm{inc}^0(c))$, and `killsFixed` applies.
- From $X$: the direct arrow `q2` and the composite of `sharp` with `q3`
  give definitionally equal cocycles.

## Adelic comparison

The private lemma `via_eq` treats one `Via` hypothesis whose two local
paths agree on every local class. It unpacks the common local inputs $t$
and the two restricted product elements $a,b$. At each place $v$ the
entries $a_v$ and $b_v$ are the images of $t_v$ along the two paths, so
they are equal by the local comparison. `RestrictedProduct.ext` gives
$a=b$, and applying `reduce` gives the required equality in $Q$.

`descentArrows` combines the two parts. The first conjunct is
`localComparison`. For the second, the three families of `Via`
hypotheses with the three components of `localComparison` at every place
give the three conjuncts of `DescentDiagram.Compatible`.
