# Constructing the inner and outer presentations

`leviCut` proves [LeviCutStatement](LeviCut.md). Write $z$ for the residual
key of the given presentation of $x$. Its GL factors are ordered from the
inside out. Given the intermediate key $y$ with the required block multiset,
family and good-type comparisons, we construct a presentation of $y$ over
$z$ and one of $x$ over $y$. Only the last GL block occurs in the second
presentation.

## From a block identity to a presentation

For a nonempty list of conjugate self-dual GL blocks, `makeLevi` starts
with a multiset identity adding two copies of this list to the residual
parameter. Taking dimensions gives the balance equation. Each GL block has
positive dimension, so for residual key $a$, ambient key $b$ and GL list
$f$ we get
\[
  \deg(b)=\deg(a)+2\sum_j\dim(f_j)>\deg(a).
\]

`filterGood` filters the expanded parameter by a predicate equivalent to
good type. The `other` condition removes both the bad blocks and their
conjugate duals. Applying this filter to the identity gives precisely the
residual good occurrences and two copies of the good GL occurrences.
Writing the multisets as sums of singletons allows the two copies to be
indexed by `Bool`. The lemma `Parameter.exists_equiv_of_map_univ_eq`
turns equality of these multisets into a label-preserving equivalence,
which supplies the occurrence data of the presentation. This accounts for
repeated labels without requiring a particular match with the original
occurrence bijection.

## Cutting at the last index

The family comparisons of $x$ with $y$ and $z$ give the comparison of $y$
with $z$ by cases on the three group indices.

The inner list retains the original first GL block. Hence if $z$ has group
`Index.splitEven 0`, the original boundary condition ensures that this block
has dimension different from one. Applying `makeLevi` to the inner list
now gives $\deg(z)<\deg(y)$. In particular $\deg(y)>0$, excluding the
split even degree-zero boundary for the outer presentation.

Splitting the original sum of singletons at the last index, using
self-duality and substituting the block identity for $y$ leaves two
copies of the last block in addition to the blocks of $y$. Applying
`makeLevi` to the singleton list gives the outer presentation and
$\deg(y)<\deg(x)$.

This is the parameter calculation in the $u=u_i$, $t>1$ case of the proof
of Lemma 6.2.1 in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
§6.2, pp. 104–105 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
Existence of $y$ and the representation-theoretic comparisons used in that
argument are separate inputs to an application of this calculation.
