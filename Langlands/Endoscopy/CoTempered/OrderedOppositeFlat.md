# Flat tests on the rational opposite parabolic

`Langlands.Endoscopy.CoTempered.OrderedOppositeFlatStatement` is an internal
criterion for applying the deformation argument of AGIKMS Proposition B.3.2
in the coordinates of `OrderedPositions.Position`. It has two parts.

First let \(Q=MN\) be a Levi parabolic in a locally compact nonarchimedean
group \(G\), and \(K\) an open subgroup with \(G=QK\) (`Covers`).
For an inducing family \(\pi_z\) on a fixed complex space, `Fixed` means
that \(\pi_z\) agrees with \(\pi_0\) on the projection of \(Q\cap K\)
to \(M\). These conditions give `FlatPicture`, including a flat extension
of every section at every parameter. The relevant notion of flatness is
constancy of the restriction to \(K\).

For the second part take an original and an opposite packet operator
\(T,U\) in a common rational position \(D\), and the rational Aubert
comparison with opposite induction. Use the opposite parabolic `oppositeQ`
from this position. The two maps to compare are the image of the original
normalized map under the Aubert functor and the opposite normalized map.
They both stop at the induction of the translated coefficient. The
identifications use the two section comparisons and separate Levi dual
isomorphisms at the initial and translated coefficients, as in `Analytic`.
The source is identified with opposite induction via `μ` and the target
already has these coordinates.

`FlatTest` asks for these choices, finite length of the two inductions and
`OnOpposite` for the two maps. In detail, `Along` requires one open
subgroup with the above factorization and two inducing families with the
specified coefficients at zero, both satisfying `Fixed`. The source
induction must be irreducible arbitrarily close to zero off zero. For each
map `Extends` requires an intertwining family on these lines. At zero its
values on \(K\) agree with the given map in the specified coordinates.
On every flat source section, every evaluation on \(K\) followed by a
linear form on the target coefficient must be continuous at zero.

Assume `OrderedFlatStatement` and `OrderedCompactStatement`, admissibility
of the opposite source, and bijectivity of the self-map of \(U\) given
finite length of this source. Then `FlatTest` implies `Analytic`. In
particular, the deformation in `Analytic` includes generic irreducibility
on both sides, although the test only requires it for the source.
