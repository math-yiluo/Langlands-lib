# Rational maximal parabolics of the symplectic group

For every finite extension \(K\) of \(\mathbf Q_p\) and every \(n\ge 0\),
`Symplectic.rationalParabolics K n` realizes the system
`Symplectic.parabolics K n` on the concrete group `points .sp n K.Carrier`.
The system consists of all parabolic point images for the rational chart
in `SymplecticRationalChart`. The field of the general linear factor is
\(K\) itself. No restriction on the residual characteristic is needed.

## Standard flags

The generic cocharacter, viewed in the standard representation, has
weights opposite to the labels
\(-n,\ldots,-1,1,\ldots,n\). These labels increase strictly and reverse
to their negatives. By `label_embedding` the cocharacter becomes diagonal
with the indicated weights. Every cut label is monotone. Thus a strict
inequality for cut weights implies the same strict inequality for the
generic weights. `diagonal_parabolic_le` gives containment of the dynamic
parabolics in the general linear group. Pullback through the closed
symplectic embedding gives `flag_standard` over the base field.

For a cut at \(k=i+1\), `dynamicModel` uses `flag_membership` to identify
the parabolic, centralizer and contracting radical on points, and
`singleLevi_eval` to check the scalar in the coordinates
\(\mathrm{GL}_k(K)\times\mathrm{Sp}_{2(n-k)}(K)\). The torus has split
rank \(n\), so `root_card_le_rank` bounds the number of simple roots by
\(n\). The points from `SplitBCSeparatingPoints` separate the \(n\)
stabilizers. `StandardFlagModels` now identifies their faces with all
standard coatoms. When \(n=0\), both sets are empty.

## Maximal proper members

The construction `CoatomModels.realization` from `RationalParabolics`
uses rational conjugation to equip every maximal proper member with
coordinates from one of the single cuts. The resulting `RationalData`
include the Levi and radical immersions, the multiplication isomorphism,
the full split component and the contracting scalar cocharacter, with
the point comparisons of `DynamicModel`. In rank zero the construction
requires no proper parabolic data.
