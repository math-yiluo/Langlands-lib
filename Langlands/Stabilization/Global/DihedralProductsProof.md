# Proof of the single-copy product formula

`dihedralProducts` proves `DihedralProductsStatement` by working on the
chosen irreducible copy of each isotypic part. The spherical copy,
individual factors, outside Haar, spherical tensor and pure tensor
statements enter as hypotheses.

For a part $a$, write $\chi_a$ for its single-copy character. Let $h$
be a family of local tests at the places displayed by `R`, and let $u$
be any test at level $S$ whose underlying function is `R.product.tensor h`.
For an optional label $o$, `reads` requires the following identity for
every such $h$ and $u$.

$$
\chi_a(\operatorname{includeLevel}(u)) =
\begin{cases}
0 & o=\mathrm{none},\\
\displaystyle\prod_{v\in R.\mathrm{places}}
  \operatorname{tr}\bigl(\pi_{v,b_v}(h_v)\bigr)
  & o=\mathrm{some}(b).
\end{cases}
$$

By `reads_iff`, `CopyProducts` for a labelling means precisely that this
identity holds separately for each part with its assigned label.

## Evaluation of one copy

By `HeckeDiscrete.fibreTrace` the compression to the chosen copy is
trace class on every test. This gives its integrated test action
`copyTestAction`. Apply the spherical copy criterion to this realization.
It gives unitarity and identifies visibility at the specified level with
the existence of a nonzero vector in the copy fixed by the outside units.
On a visible copy it also gives the spherical character from a joint
label in the fibre.

Every product test has a symmetric representative by `heckeFamilyProduct`.
Its underlying function equals the level test, so the trace of the test
action on this representative equals the desired single-copy character.
The representative is invariant on the left under the outside units by
`represents_invariant`. Hence `heckeTensor` puts the image of the
integrated operator in the outside fixed space. For an invisible part
that space is zero, so the operator and its trace vanish.

Suppose instead that the part is visible, and take any tuple of labels
occurring separately in the copy. Since `copyTestAction` uses the
original action `copyAction`, the individual maps in `Occurs` give
`OccursSeparately` with identity coordinates on the place groups.
The individual factors criterion uses the nonzero fixed vector to
obtain a nonzero multilinear intertwiner into the outside fixed space.
The images of the individual maps need no fixed-vector condition.

In `fixedTrace` the spherical tensor criterion uses the spherical
character to give pure tensors whose inner products factor and whose
span is dense in the fixed space. The pure tensor criterion then gives
a product basis $C$. The test already includes the outside unit, so
the scalar multiplying the test in `heckeTensor` is $1$. Calibration
with this same scalar gives $1\cdot C.c=1$ in $\mathbb C$, cancelling
the Haar factor in the trace formula. This proves the displayed product
for every tuple whose entries occur.

## Existence and uniqueness of labels

Fix a tuple $b$. By `Separates`, at each $v$ choose a test whose trace
at label $j$ is $\mathbf 1_{j=b_v}$. The ordinary twist is the identity,
so it preserves the outside subgroup. Thus `jointTensor` puts the product
of these tests at the required level, using `R.level` and `R.finite`.
The right side of the displayed identity is then one exactly for
$\mathrm{some}(b)$. Any different tuple has a zero factor, and the
absent label gives zero by definition. This proves `value_injective`
by testing each possible tuple. If there are no tuples, the only
optional label is `none`. Consequently `reads_unique` recovers at most
one optional label from a part's character.

Assign `none` to an invisible part. On a visible part choose an occurring
entry separately at each place. The resulting tuple satisfies `reads`
by `traceProducts`, and so does every other tuple whose entries occur
there. Uniqueness forces all these choices to agree. This gives both
directions of the occurrence criterion. Choosing the labels for all
parts gives `CopyProducts`, and pointwise uniqueness gives equality of
any two such labellings by function extensionality. This argument places
no restriction on how many parts can share a tuple.
