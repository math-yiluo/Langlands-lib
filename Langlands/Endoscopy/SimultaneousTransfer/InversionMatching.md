# Matching rows for inversion with the auxiliary point

`Inversion.graphMatching` constructs a `LocalMatching` from the inversion
twist of $\mathbf G_m$ to the trivial group with its identity auxiliary
extension. The field $F$ is a finite extension of $\mathbf Q_p$ with its
canonical topology. One chooses a Borel Haar measure on $F^\times$ and a
quadratic graph in the product of the dual torus and the local Weil group.
The source and auxiliary characters $\omega$ and $\chi$ are trivial.

These are the toral specializations of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, I.1.10 pp. 13–14, I.2.1–2 pp. 28–33
and I.2.4 pp. 34–35 (`moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
See [InversionNorm](InversionNorm.md) for the geometric quotient,
[InversionPairing](InversionPairing.md) for the pairing convention and
[PointStable](PointStable.md) for the actual auxiliary test functions.

## Centralizers and measures

Every rational source point is regular and belongs to the unique target
row. The rational classes are indexed by $F^\times/F^{\times 2}$.
`normReps` takes the image of these classes under `rationalRep` and proves
coverage and separation by the conjugacy criterion.

`localTransfer` uses a common torus parameter and conjugators from the
geometric norm chart. The source neutral group is trivial by the
calculation for $\mu_2$, and the projected target neutral group lies in a
singleton. Their unique homomorphism agrees with the torus map at the
identity. Its kernel is finite, and it is continuous, open and injective
on the whole source neutral group. Both Haar measures are counting
measures, hence it preserves them on this neighborhood. Together with
coherence under conjugation this gives `compatibleMeasures`.

## Comparison for every choice of representatives

`graphFactors` pulls the cycles and root products of `rationalBifactor`
back along the source coordinate of each matching pair. The normalization
at the unit yields `rationalFactor`. Its ratio identity and invariance
under twisted conjugation give the two factor laws, since all pairs match
and both characters are trivial.

`graph_row_any` identifies the resulting row on each source test $f$ with
that in [InversionGraphTransfer](InversionGraphTransfer.md), namely

$$
  |2|_F^{1/2}\sum_a \Delta(x_a)\,I_{\mathrm{full}}(x_a,f).
$$

Here $x_a$ is the chosen rational point for square class $a$. The proof
reindexes an arbitrary finite transversal by sending each representative
to its square class. The common outer factor is the square root from the
norm determinant. The component index is two at every point, and its
reciprocal converts the neutral quotient integral to the full quotient
integral exactly once. Conjugation invariance of both the graph factor and
the scalar orbital integral proves equality term by term. Thus
`graphMatching_row` also holds for the transversal selected as a function
of the locus in `LocalMatching.rows`.
