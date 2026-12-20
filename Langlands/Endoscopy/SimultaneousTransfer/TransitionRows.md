# Transfer rows under a change of auxiliary data

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.5 p. 38 and I.2.6 p. 40
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`)
compare transfer factors for two auxiliary choices and transport transfer
across an isomorphism. Here the source space, character, orbital measures
and source coordinates are fixed. The module derives the commutative
diagram from explicit comparison hypotheses in the coordinates of
[TransitionOrbit](TransitionOrbit.md) and [MatchingRows](MatchingRows.md).

For a pair of lifts $p,q$ related by `ChartIso.paired`, write $w(p,q)$
for the multiplier of the transition $L$. A `Linked` pair consists of two
matching pairs with such lifts and **the same source element**. The
predicate `Transition.Normalization` requires equal twist determinants.
On paired lifts with $q$ a matching row, $p$ must also be a row and
the source loci must agree. For two links $(p,x)\sim(q,x)$ and
$(r,y)\sim(z,y)$ it requires the bifactor relation

$$
 \Delta_2(q,x;z,y)= w(p,q) w(r,z)^{-1}\Delta_1(p,x;r,y).
$$

If links exist, one must also supply a link at which the absolute
factor satisfies $\Delta_2(q,x)=w(p,q)\Delta_1(p,x)$. Dividing by the
factor at this link proves the absolute formula everywhere on the links
(`Normalization.factor`). With equal loci the same formula holds after
extension by zero, including on empty rows.

`NormData.consistent` selects a finite transversal using just the source
locus and proof of existence. Proof irrelevance makes the selections
identical for equal loci. `Factors.rows` uses this selection in every
row. The source index is then identical term by term and the twist
normalizations coincide, so the second coefficient vector is $w(p,q)$
times the first (`Normalization.coeff`). This construction does not
require a change of rational representatives.

`Normalization.restricts` uses the interior of the second projection
of the pairing relation. Its density, density of the second row set
and local constancy of stable evaluations ensure that evaluations on
their intersection separate stable classes. The individual source
comparison is the identity, represented by the singleton vector of
coefficient one at each index.

Given the convergence, alignment, coherence, covariance, class
correspondence, density and local constancy hypotheses of
`Aligned.descent`, and the row density and normalization above,
`Normalization.transfer` applies `RowRestrictionStatement` to show
that the unique stable transition $b$ induced on tests satisfies
$b\circ U=U'$ for any two transfers for these rows. Taking identical
data and transfer on both sides gives $b\circ U=U$. This implication
does not construct the auxiliary comparison character or verify the
bifactor relation for a given endoscopic datum.
