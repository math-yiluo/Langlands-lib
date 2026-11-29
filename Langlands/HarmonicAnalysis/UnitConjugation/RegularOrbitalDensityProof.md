# Harish-Chandra's theorem on regular orbital density

`Langlands.HarmonicAnalysis.lieAlgebraRegularOrbitalDensity` proves
`Langlands.HarmonicAnalysis.LieAlgebraRegularOrbitalDensityStatement.{u,v}`. Let `A`
be a finite-dimensional semisimple algebra over a nonarchimedean local field of
characteristic zero. If a Schwartz–Bruhat test has zero regular orbital integrals for
every compatible convergent quotient normalization, every conjugation-invariant
distribution on `A` annihilates it. The proof treats finite products and nonsplit
simple factors and keeps the field and algebra universes independent.

## Nilpotent orbital inputs and normalized bounds

The nilpotent convergence and homogeneity theorems give convergent compatible
orbital measures and their square-dilation laws. The convergence proof uses the
kernel flag to construct an invariant orbit measure finite on compact sets. The
homogeneity proof uses scalar conjugacy and the modulus on the orbit stabilizer.
Finite-orbit spanning identifies the invariant distributions supported on the
nilpotent cone as the span of the nilpotent orbital distributions.

The normalized Cartan bound follows by induction on dimension. The finite-test
germ expansion and the square-dilation laws propagate bounds on annuli toward
zero. At a noncentral semisimple point, principal averaging with matched quotient
measures transfers an orbital integral to one test on a smaller centralizer. The
complementary factor in the discriminant is bounded locally. This gives the bounds
on compact annuli in the intersection of a fixed Cartan and the trace orthogonal of
the center. Central translation and compact control of the relevant Cartan
parameters give the bound on the full regular part of the Cartan.

## Fourier local summability

The normalized bound controls the compact truncations in the elliptic averaging
argument. The logarithmic factors of the resulting Cartan majorant are absorbed
using integrability of a small negative power of the discriminant under Weyl
integration. Truncation stabilization and dominated convergence provide elliptic
Fourier local summability. For the nonelliptic case the regular element commutes
with a noncentral idempotent. Compact Iwasawa factorization and parabolic averaging
transfer the Fourier density from its smaller semisimple centralizer. The induction
in `RegularOrbitalFourierRegularityReduction` gives local summability at every
regular element.

## Density induction

`lieAlgebraRegularOrbitalDensityFromLocalSummability` now applies with the proved
nilpotent and Fourier inputs. Semisimple descent proves the induction step on tests
vanishing on central translates of the nilpotent cone. In the noncommutative case,
the projected trace-square polynomial yields invariant clopen cutoffs that preserve
regular orbital vanishing. Its zero locus has Haar measure zero and contains the
central nilpotent translates. Fourier local summability and dominated convergence
therefore give Fourier stability in that dimension. The center decomposition passes
this stability to the trace-orthogonal complement using a central test of nonzero
integral. Nilpotent homogeneity gives the required annihilation on that complement.
The central translate reduction then proves the density assertion. In the
commutative case the trace-orthogonal complement is zero and its annihilation
follows directly from nilpotent spanning and evaluation at the origin.

The target is Harish-Chandra, *Admissible invariant distributions on reductive p-adic
groups*, notes by DeBacker and Sally, University Lecture Series 16 (AMS, 1999), §3,
Theorem 3.1, p. 17. The density proof uses the nilpotent results and descent of
§§3.1–3.5, pp. 17–29, and the local summability assertion in Theorem 1.1, p. 5. The
proof of the normalized Cartan bound uses the germ and descent arguments of Robert
E. Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie algebras*, Clay
Mathematics Proceedings 4 (2005), §§17.2 and 17.5–17.11, pp. 460–464.
