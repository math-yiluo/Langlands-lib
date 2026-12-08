# Transfer of regular tests at finite places of a cyclic extension

For a cyclic extension of number fields, fix a finite place of the
base field, a basis for restriction of scalars, a unitary Hecke
character with the norm kernel, and a nonzero sign eigenvector.
Use any lower Haar measure and upper Haar measure giving the
integral points mass one.
`cyclicInductionFinitePlaceRegularTransfer` gives an upper
Schwartz–Bruhat matching test for every regularly supported lower
Schwartz–Bruhat test. The matching uses the local component of the
determinant character and the local cyclic induction factor.

The cyclic product coordinates identify the completed upper algebra
with a product of copies of a finite completion of the upper field.
The local norm theorem identifies the kernel of the local character
with the norm subgroup from that coordinate field. The global
eigenvector maps to a unit in the tensor algebra, so its coordinate
is nonzero. The integral points in the product coordinates are the
integral points of a Levi subgroup. Equality of Haar measures
normalized on this compact open set gives the measure required by
`cyclicInductionCompositeRegularTransfer`. The last step identifies
the residue-normalized absolute value in that lemma with the
one in the local cyclic induction factor.

The reduction to a field transfer by normalized constant term
follows Henniart–Herb, §7.8.
