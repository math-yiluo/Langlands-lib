# Local summability of Fourier transforms of regular orbital integrals

`Langlands.HarmonicAnalysis.regularOrbitalFourierRegularity` proves
`Langlands.HarmonicAnalysis.RegularOrbitalFourierRegularityStatement.{u,v}`, the local
summability part of Harish-Chandra's Theorem 1.1 for unit conjugation on a
finite-dimensional semisimple algebra `A` over a nonarchimedean local field `F` of
characteristic zero. For a regular `X`, Haar measures on `Aˣ` and on the centralizer of
`X`, a compatible quotient measure and convergent orbital integrals, the Fourier
transform of the orbital distribution of `X` is integration against a locally
integrable function on `A`. The field and algebra universes are independent, `A` may be
a finite product, and its simple factors need not be split.

The module also records two intermediate theorems with their Library statements:
`normalizedCartanOrbitalBound` proves `NormalizedCartanOrbitalBoundStatement.{u,v}`, and
`ellipticFourierAveraging` proves `EllipticFourierAveragingStatement.{u,v}`.

## Structure of the proof

The final theorem applies `regularOrbitalFourierRegularityReduction`, which is a strong
induction on the dimension of `A`. A regular element is either elliptic, or it commutes
with a noncentral idempotent `e`. In the second case it is regular in the centralizer
`M` of `e`, which is semisimple of smaller dimension. The reduction therefore has two
premises: the elliptic case `EllipticRegularOrbitalFourierRegularityStatement`, and the
parabolic descent `RegularOrbitalFourierDescentStatement` from `M` to `A`. Both are
supplied here without hypotheses.

## Parabolic descent

`idempotentParabolicIwasawa` gives a compact open subgroup `K` of `Aˣ` with `Aˣ = P K`,
where `P` is the group of units `p` with `(1 - e) p e = 0`. It is proved from the
Wedderburn–Artin decomposition and the matrix case over a division algebra.
`regularOrbitalFourierDescentReduction` uses this factorization. Averaging a test over
`K` and integrating over the upper corner `e A (1 - e)` gives a constant term `f_P` on
`M`. The orbital integral of `X` on `A` is a positive multiple of the orbital integral of
`f_P` on `M`, and the constant term commutes with the Fourier transform. A locally
integrable density on `M` for the Fourier transform of the orbital distribution then
pushes forward to a locally integrable density on `A`.

## The elliptic case

`ellipticRegularOrbitalFourierReduction` derives the elliptic case from
`EllipticFourierAveragingStatement`. Near a regular elliptic `X`, Howe's finiteness
theorem and a comparison of orbital integrals identify a positive multiple of the Fourier
transform of the orbital distribution, on tests with a given compact support, with an
average over the unit group modulo its center of the Fourier transform of one test `g`
supported on the regular elliptic conjugates of the centralizer of `X`. The averaging
statement gives a locally integrable density for that average, and local densities glue.

`ellipticFourierAveragingFromNormalizedBound` derives the averaging statement from
`NormalizedCartanOrbitalBoundStatement`. The average is the limit of its truncations to
compact norm cutoffs in the central quotient. The Fourier transform of `g` has vanishing
constant terms along every noncentral idempotent. Averaging over a small compact open
subgroup therefore cancels the part of a truncation that is far out in a Cartan
direction, with a cutoff radius polynomial in the reciprocal of the discriminant. There
are finitely many conjugacy classes of regular Cartans. On each, the truncations
stabilize at every regular point and are dominated by a power of the logarithm of the
discriminant times the orbital integral of a positive test. The normalized bound controls
that orbital integral by a constant times the reciprocal square root of the absolute
value of the discriminant.
The resulting majorant is locally integrable by the Weyl integration formula and the
local integrability of a small negative power of the discriminant on each Cartan. The
regular set is conull, so dominated convergence gives the locally integrable density.

## Elliptic subgroup orbital distributions

`subgroupEllipticRegularOrbitalFourierRegularity` assumes Howe finiteness
for an open normal subgroup of the units. It applies the normalized
Cartan bound to the weighted Fourier average and uses
`subgroupEllipticRegularOrbitalFourierReduction` to obtain a locally
integrable density on the algebra. The weight restricts the comparison
to the subgroup orbit.

## The normalized bound

`normalizedCartanOrbitalBound` applies `normalizedCartanOrbitalBoundFromNilpotent` to
three proved inputs. `lieAlgebraNilpotentOrbitalConvergence` constructs convergent
invariant measures on nilpotent orbits. `lieAlgebraNilpotentInvariantSpanReduction` then
shows that the nilpotent orbital distributions span the invariant distributions
supported on the nilpotent cone. `lieAlgebraNilpotentOrbitalHomogeneity` gives their
scaling under dilation by squares. The implication is again an induction on the
dimension. On the part of a Cartan orthogonal to the center, semisimple descent to
smaller centralizers bounds the normalized orbital integrals on compact sets away from
zero. The germ expansion on a finite-dimensional space of tests and a comparison of the
homogeneity degrees propagate the bound on an annulus toward zero. Translation by the
center extends the bound to the whole regular part of the Cartan.

## Sources

The target is Harish-Chandra, *Admissible invariant distributions on reductive p-adic
groups*, notes by DeBacker and Sally, University Lecture Series 16 (AMS, 1999), §1,
Theorem 1.1, printed p. 5. The induction and parabolic descent follow §§1.2–1.4, printed
pp. 6–11. The elliptic case follows §1.5, Theorem 1.18, printed p. 12, and §1.6,
Lemma 1.19, printed pp. 12–13, with the unit group modulo its full center in place of
the quotient by the split component of the center. The truncation argument for the
averaging statement is a Lie algebra counterpart, written with idempotents of the
algebra, of the group argument in Harish-Chandra, *Harmonic Analysis on Reductive p-adic
Groups*, Lecture Notes in Mathematics 162 (1970), Part VIII. The normalized bound is
the Lie algebra form of Part VI §1, Theorem 13, printed pp. 63–64 of the same notes. Its
proof here uses the germ expansion and descent arguments of Robert E. Kottwitz, *Harmonic
analysis on reductive p-adic groups and Lie algebras*, Clay Mathematics Proceedings 4
(2005), §§17.2 and 17.5–17.11, printed pp. 460–464, and the nilpotent homogeneity and
spanning results of §§3.1–3.2 of the 1999 notes, printed pp. 17–22.

The statement does not include the two further clauses of Theorem 1.1, local constancy
of the density on the regular set and local boundedness of its product with the square
root of the discriminant, and this module does not prove them.
