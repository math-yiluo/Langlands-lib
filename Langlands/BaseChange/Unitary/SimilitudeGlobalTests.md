# Global tests for unitary similitude base change

Clozel, *The fundamental lemma for stable base change*, Duke Math. J. **61**
(1990), Lemma 6.5(a), p. 289, gives the constant orbital-value condition
at the stabilizing place. Section 6.3 uses regular charts and localization
on pp. 293 and 295 and a simple trace formula for cuspidal tests on the
quasi-split group on pp. 293–294. Here the definite division algebra form
of `SimilitudeGlobalDatum` gives compact quotients by the positive split
centre, to which the ordinary and twisted compact trace formulas apply.

The local ordinary fibre consists of the rational classes in one geometric
conjugacy class. The upper fibre consists of rational twisted classes whose
ordered norms are geometrically conjugate to the diagonal base point. An
empty upper fibre imposes zero ordinary stable orbital value. The local
elliptic condition makes the scalar the split component of the centralizer
torus. At the stabilizing place both supports are elliptic regular, and the
upper support lies over ordinary norms. Constant individual integrals there
refer to the rational classes of each fibre, while matching compares their
sums. `SimilitudeStabilizingBumps` asks for a matching pair with nonzero
values at any chosen regular elliptic norm pair. For both comparisons the
centralizer Haar measures are related by centralizer isomorphisms induced
by geometric conjugation. This uses the regular centralizer transport
of Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math.
J. **49** (1982), §3, pp. 788–789 and Proposition 5.7, pp. 804–805.

The tensors use one joint real test, a finite product of local
Schwartz–Bruhat functions, and volume-one compact-open unit tests outside
the retained places. `SimilitudeGlobalFiniteMatch` specifies the local Haar
measures, the generator-invariant upper finite level, local matching, and
the cutoff. Both the marked places and the division place are retained.
The option used in extraction leaves the two tests at the prescribed
place free. The local centralizer transports and representative families
are still specified there.

Definiteness gives positive scalar and compact unitary coordinates at the
real places. At a fixed finite level, a full lattice from positive units
congruent to \(1\), together with the diagonal positive split centre, acts
trivially. `SimilitudeArchimedeanChart.AtLevel` expresses this through the
kernel of the quotient map to a torus with one fewer scalar dimension.
The upper coordinates have one cyclically permuted factor for each real
place in the extension. The norm on scalar tori is surjective and carries
probability Haar to probability Haar. Real matching tests the cyclic product
against continuous compactly supported ordinary class functions.

`IsSimilitudeArchimedeanProjection` describes a scalar lift that pushes
forward to the conjugate of one torus character, multiplied by a product
of compact character projectors for probability Haar. The upper tests use
repeated compact types and the lower test is projected to the
corresponding character when the upper character is a norm pullback.
An upper character outside norm pullbacks has a matched lower test with zero
integrated action. The rank statements are for the images of the integrated
operators after projection. When the generator moves an upper compact type,
the twisted trace of that sector vanishes.

Labesse,
*Fonctions élémentaires et lemme fondamental pour le changement de base
stable*, Duke Math. J. **61** (1990), §6, pp. 528–529, separates the trace
identities by archimedean component and uses a common finite level to keep
the spectral family fixed as the elementary parameter varies. The compact
character projector transfer specializes the ordered cyclic-product
convolution of Arthur and Clozel, *Simple Algebras, Base Change, and the
Advanced Theory of the Trace Formula* (1989), Chapter I, §5, pp. 48–49,
to the compact factors with probability Haar. Compactness gives finitely
many double cosets modulo the real group and finite level. Torus Fourier
analysis and the compact character decomposition give finite multiplicity on
each real orbit at a fixed character and compact type. The scalar decomposition
uses the convention of
`Langlands.HarmonicAnalysis.TorusFourierInversion`.

The input to the ordinary compact quotient formula is a finite sum of
convolutions of continuous compactly supported functions. The trace actions
use the Library's \(L^2\) spaces, and the central averages use its
`normalizedPositiveHaarMeasure` for each group.
`similitudeDiagonalHaar` is the measure \(\mu=dr/r\) on the shared scalar
parameter group. It transports Lebesgue measure in \(t=\log r\) along the
diagonal scalar with real coordinate \(e^t\) and finite components \(1\).
In `SimilitudeDiagonalHaarComparison`, write `positiveHaarMeasure` as
\(c_0\mu\) and let \(c_G,c_H\) be the two `decompositionHaarScalar` values.
The Library's central averaging measures are
\(\rho_G=(c_0/c_G)\mu\) and \(\rho_H=(c_0/c_H)\mu\).
Using \(\mu\) for disintegration moves the same two factors to the respective
norm-one Haar measures. The power map \(p_l(r)=r^l\) satisfies
\((p_l)_*\mu=l^{-1}\mu\) and \((p_l)_*\rho_H=(c_G/(l c_H))\rho_G\).
The compact scalar tori for the archimedean projections carry probability Haar.

For the twisted formula, representatives cover the rational classes whose orbits
meet the nonzero locus after central averaging. The orbit-closedness and
compact-centralizer-quotient conditions
are taken on the norm-one group, with the rational subgroup and the
generator action of the formula. `SimilitudeGlobalTraceInputs` includes the
trace-class conditions and the finite geometric expansions of the ordinary
and twisted operators. See
`Langlands.TraceFormula.GroupSchemeCompactQuotientTraceFormulaProof` and
`Langlands.TraceFormula.GroupSchemeSimpleTwistedTraceFormula`.
