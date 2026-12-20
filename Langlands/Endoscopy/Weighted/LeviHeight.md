# Rational character heights in the real Levi flat

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, §16.1, p. 150, uses
$\mathfrak a_{M,v}=\operatorname{Hom}_{\mathbb Z}(X^*_{F_{0,v}}(M),\mathbb R)$
for the local heights. The weight is the volume of the hull of the
projected negatives of the heights. The following internal comparison
expresses this prescription in the lattice coordinates of
`PairedWeightSpaces`.

For a connected reductive Levi $M$ over a nonarchimedean local field $F$,
let $P$ specify a torus and a pinning after extension to $F^{\mathrm{sep}}$.
The coordinates $L$ identify the geometric character lattice with $D.X$
and the root indices with $S$. The map `LeviHeight.restrict` on rational
characters restricts to the torus, extends scalars and applies the inverse
of the lattice identification.

Choose a real frame $e$ of the cocharacter space. The space `fixedFlat e ρ S`
consists of vectors annihilating the Levi roots and fixed by the finite
action $ρ$. For such a vector $v$, `LeviHeight.eval` is given by

$$
  \chi\longmapsto e(v)(1\otimes\operatorname{restrict}(\chi)).
$$

`LeviHeightStatement` asks that this real linear map be bijective when the
Galois action on the character lattice agrees in the given coordinates
with $ρ$ through the unramified quotient. This is the dual comparison
suggested by restriction of rational characters to the split component:
the fixed central directions are the real cocharacters of that component,
and passage to real coefficients removes a finite lattice index. The
statement concerns heights before any choice of measure.

Given bijectivity, `LeviHeight.lift` is the inverse map. Its evaluation
identity `lift_apply` follows from the inverse law. `LeviHeight.project`
orthogonally projects that lift to the relative flat for $S$ and the full
root set. `LeviHeight.weight` unfolds both definitions to identify the
Euclidean hull weight of any finite collection of projected heights with
`pairedProjectedWeight` of their lifts. The choice of signs belongs to the
input collection. The projection uses the metric in the chosen frame.
