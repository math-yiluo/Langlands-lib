# A p-adic realization criterion for the Arthur plane

`PadicPlane.application` specializes the character relations of
[Atobe, Gan, Ichino, Kaletha, Mínguez and Shin](https://arxiv.org/abs/2410.13504v3),
§§1.6 and 5.4 (pp. 21–23 and 102–103), to the Arthur plane of
$\mathrm{SO}_3$ over a `PadicField` $F$. The degree induction uses
§1.10 (pp. 29–33) and Hypothesis 5.1.1 (p. 97). This is a conditional
application of the [plane transfer calculation](LocalPlaneTransfer.md).

## Realizing the rows

`Data` uses the local Weil group of $F$ and its p-adic norm. It includes
operators on the packet table, swaps through standard degree two,
tensor comparisons for good blocks and duality on diagonal Weil
representations for bad blocks. These give the family used on all three
rows of each splitting.

`Realization` identifies the old occurrences with those of the given
packet and supplies smooth isomorphisms from the latter models to the
sharp models. An old label has a supporting Levi with a basis of
$\mathbf Q\otimes_{\mathbf Z}X_F^*$ indexed by `Fin (d / 2)`.
For $d\leq 2$, `Realization.comparison` computes the required parity
by taking the dimension of this space. It identifies the labels by
irreducible isomorphism classes. The connected computation uses the
rational chart. For full even orthogonal groups the computation is
an explicit hypothesis.

## Character relations

`application` takes `Below` and `Early` at $\mathrm{SO}_3$.
The [degree argument](LocalBoundaryProof.md) gives the tempered data
on the exchanged Deligne plane, including injectivity, hence multiplicity
freedom. For the Arthur plane, the [factor calculation](LocalFactorsProof.md)
uses the ordinary Weil twists to prove co-temperedness of the ordered
factors. Their degrees sum to two. A group equivalence with
$\mathrm{GL}_0(F)$ at each split degree-zero endpoint on this table
gives the triviality needed to convert between the two index conventions.

`Augmentation` supplies a twisted trace diagram resolving the principal
model in degree one. On one vector with nonzero image the quotient
action must agree with the chosen extension. The plane sign cancels
the degree-one sign in `normalized_euler`, so the extended character
is the negative of `planeEuler`.

Given the realizations of the main and ordered factor rows and the two
comparisons of matching tests, `plane_of_rows` now yields both character
relations with the point indices, multiplicity freedom and the prescribed
pairing on the original packet. The [index comparison](LocalIndexProof.md)
also gives the relations in the row convention. The result includes
`ArthurTrace` and the signed twisted trace formula. Construction of the
input models, resolution and matching comparisons remains a hypothesis.
