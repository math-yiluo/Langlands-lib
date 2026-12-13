# The finite central product of a connected group with compact centre

`Langlands.RealReductive.compactCentreDerivedProduct` proves
`CompactCentreDerivedProductStatement R`. For a connected linear real
reductive group `G` with compact centre, put `D = [G,G]` and let `S` be
the identity component of the centre. The proof constructs one product
`R.derivedCentreProduct hc` and then supplies its `CartanData` for each
compact Cartan subalgebra. It does not require the existence of a compact
Cartan.

## The product

The velocities of curves in `D` contain the derived ideal, and central
Lie vectors exponentiate into `S`. Thus multiplication from `D × S` has
open image by the inverse function theorem. Connectedness gives
surjectivity. Its kernel is central and embeds in the finite centre of
`D`. These arguments are in `SubgroupVelocities` and
`DerivedCentreSurjection`.

To obtain the inherited linear structure, `PolynomialEnvelope` and
`DerivedPolynomialCentre` control the subgroup cut out by the polynomial
equations of `D`. Determinant identities on invariant complex subspaces
force its intersection with the centre to be finite. Its identity
component contains `D`, has finite centre and hence is perfect, so equals
`D`. `DerivedReductive` constructs both inherited realizations and proves
semisimplicity of the derived Lie algebra.

`DerivedCentreCover` gives the covering, the comparisons of norm-one and
maximal compact subgroups, and the Haar product formula by scaling the
derived Haar measure. `DerivedCentreLie` supplies the Lie projections and
exponential identities. `DerivedCentreProduct` compares regularity by
splitting the adjoint characteristic polynomial, descends smoothness by
lifting exponential charts, and proves smoothness of continuous torus
characters by the exponential addition law.

## The Cartan comparison

`RealReductiveGroup.derivedCentreCartanData` uses the inverse image of the
compact Cartan in the derived Lie algebra. `DerivedCompactCartan` splits
the Cartan as this inverse image plus the Lie centre. Trace orthogonality
of the two summands identifies the coroot vectors and their pairings.
`DerivedCompactRoots` identifies the nonzero root spaces because projection
followed by inclusion fixes brackets, and the common involution detects
compact roots. Finally `DerivedCompactWeyl` removes the central factor from
normalizer representatives, compares the conjugation kernels, and proves
the Weyl action and determinant identities. The latter uses the identity
action on the central summand.

The structural reduction is used in Borel–Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups*, second
edition (2000), II.5.1 and proof of II.5.4, printed pp. 40–41. The
arguments above establish the comparisons for the specific realizations,
measures and Cartan data of the statement.
