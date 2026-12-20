# Codimension of a constant defect stratum for large degree

`largeDegree` proves `LargeDegreeStatement` by applying `sectionIncidence`
to the weights given by `Hitchin.cameralWeight`. The estimate is Ngô,
*Le lemme fondamental pour les algèbres de Lie*,
Proposition 5.7.2, printed pp. 103–104. The local calculation uses the
relation between the normalization defect and the discriminant in §4.9,
printed p. 70.

## The uniform degree bound

Transport of the pinned base preserves the heights of the roots. Hence
the finite supremum defining the characteristic bound is unchanged,
including when there are no roots. The weighted linearization from
`toralTwistLinearization` and `weightedTwist` puts the family of twisted
Chevalley bases in the scope of the section incidence estimate. For a
fixed defect $d$, this gives a threshold $N$ before choosing the line
bundle or the scheme of sections. Use $\max(N,2g)$, where $g$ is the
genus, to ensure the degree bound for the cameral weight formula as well.

The regular open is locally Noetherian because its ambient parameter
scheme is locally of finite type over a field. Finiteness of the toral
cover from `toralTwistCover` passes to the line twist. We can therefore
apply `cameralDeltaExtensionInvariant` to the given family. The cameral
weight formula supplies a finite positive support on each geometric
fibre and identifies the sum of the weights with the geometric defect.
For the codimension conclusion of the incidence estimate, it remains
to realize each positive weight in split coordinates.

## The prescribed disc

Let the disc be defined over $K$ and the parameter over an extension
$\Omega$. Both fields are algebraically closed and satisfy the same
characteristic bound. Over $K$, choose invariant generators by
`toralPolynomiality`, a line frame by `DiscCover.lineFrame` and an
outer frame by `DiscCover.torsorFrame`. The trivialization given by
`toralDisc` is defined over $K$. After extension to $\Omega$, it
expresses the section by a toral quotient arc $a$ whose coordinates
are the evaluations of the extended generators.

The regularity conclusion of the cameral weight formula makes the
discriminant of $a$ nonzero by `DiscCover.discriminant_ne_zero`.
Representability of the outer torsor gives a map from the extended
disc to the frame cover. In this frame `DiscCover.framed_square`
identifies the cameral algebra of $a$ with the pullback cover,
equivariantly for the Weyl action. Its finiteness follows from
`Local.lieDefectIndex`. Applying the weight formula to this square
identifies the local weight $n$ with the invariant Lie defect dimension
in the same index theorem. Thus for any free cameral lift $y$ we have

$$
2n + c(y) = \operatorname{ord}(\mathfrak D(a)),
$$

where $c(y)$ is the cameral conductor.

Finally `split_of_arc` extends the generators by `generatorExtension`.
Polynomial extensionality and the inverse generator equivalence in
`recover_arc` show that the homomorphism reconstructed from the local
coordinates is exactly $a$. The free lift given by
`Local.cameralMonodromyOfRegularArc` and the identity above witness
`HasSplitDefect`. This gives the required local charts and hence
codimension at least $d$.
