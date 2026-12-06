# Invariant spanning from convergent nilpotent orbital measures

`Langlands.HarmonicAnalysis.lieAlgebraNilpotentInvariantSpanReduction` derives
`LieAlgebraNilpotentInvariantSpanStatement` from
`LieAlgebraNilpotentOrbitalConvergenceStatement`. Both propositions range over
finite-dimensional semisimple algebras over nonarchimedean local fields of
characteristic zero, with independent field and algebra universes.

The nilpotent cone is the zero set of \(X \mapsto X^{\dim_F A}\). For the forward
inclusion, apply the bound on the kernels of powers of a linear endomorphism to
left multiplication by \(X\), and evaluate at \(1\). Continuity of this power map
gives closedness. Conjugation preserves nilpotence, and `nilpotentOrbitFiniteness`
supplies a finite set of orbit representatives.

For each representative, the hypothesis supplies a convergent compatible
quotient measure. Its orbital distribution is invariant and supported on the
closure of the orbit. Every orbit point also belongs to the support. The
support argument works for the image of any open quotient set with the
orbital measure restricted to that set. The pullback of a compact clopen
neighborhood of the point intersects the given quotient set in a nonempty open
subset. This intersection has positive measure by compatibility and finite
measure by convergence for the characteristic function. The orbital
distribution therefore detects that test.

`finiteOrbitDistributionSpanning` now puts the supported invariant
distributions in the span of the finite family. The inclusion into this
finite-dimensional span gives finite-dimensionality. Each family member belongs
to `nilpotentOrbitals A` by its defining measure data, so its span is contained
in the span of all nilpotent orbital distributions.

This is the spanning assertion of Harish-Chandra's *Admissible invariant
distributions on reductive p-adic groups* (notes by DeBacker and Sally, AMS,
1999), §3.2, Lemma 3.3, printed p. 19, with the measure existence and convergence
from §3.1 taken as a premise. The abstract closed finite-orbit theorem implements
the orbit induction, using closed restriction and proportionality on a single
orbit as in Lemmas 3.4–3.7, printed pp. 19–21.
