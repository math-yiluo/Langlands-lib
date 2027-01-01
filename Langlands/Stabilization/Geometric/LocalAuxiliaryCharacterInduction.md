# Stable induction with the full auxiliary character

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 37–39, uses stable arguments induced from proper Levis on the
auxiliary extension to verify cuspidality in (3.2′). The full lifted
central character on the stable arguments is important here. This
module constructs induction between the projection images defined in
`LocalAuxiliaryCharacter`.

`HeightSection.finite_on_translates` proves that the translates of a
compact set by the centre meet only finitely many heights of a section.
The original compact set meets finitely many heights and for each such
height there is only one translated height on the section.
`FullCentre.on_section` therefore needs only a finite sum of kernel
character slices to represent the values of a compact full-character
class there. Outside this finite set a nonzero slice would give a point
in the support of the original test at an excluded height.

`FullCentre.Inclusion` identifies the lifts and their characters via the
Levi inclusion upstairs and relates the two projected heights.
Surjectivity on the lifts gives a lower section mapping into the
ambient section by `HeightSection.exists_subset`. The stable constant
term of the finite sum just constructed realizes the required common
regular values on that lower section. Under smoothness of the lower
character and compactness of the full height fibres on the lower
lifted centre, `realize_compact` constructs a lower full-character
compact class giving these values throughout the common regular set.

For any almost compact stable classes agreeing on the common regular
set, `RestrictionParameters.pairing_induce` proves equality of the
pairings on induced arguments. The transpose of stable restriction
transports singleton parameter support to the image singleton by its
compatibility with clopen cuts. This leaves one height in the ambient
sum. The given continuous parameter inclusion and local constancy of
the heights make the corresponding two slices agree near the lower
parameter. `germ_eq` transfers this agreement to singular arguments.
`value_eq` sums over finite parameter support, using a linear extension
of the induced pairing from the geometric subspace.

Applied to the compact classes, this comparison gives the kernel
inclusion for descent. `Inclusion.induceCharacter` is the resulting
linear induction on full-character geometric distributions.
`induceCharacter_eval` retains the pairing comparison on the full
central orbital images. `restrict_zero_iff` proves that vanishing
against these induced distributions is equivalent to zero stable
constant term on every height slice, for this Levi.

The section argument uses `HeightComparison` for the full and projected
charts. For induction the comparison is supplied on both groups. Thus
compact cuts can use a finite union of full height orbits on either side.
