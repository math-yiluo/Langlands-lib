# Proof of homogeneity of nilpotent orbital integrals

`Langlands.HarmonicAnalysis.lieAlgebraNilpotentOrbitalHomogeneity` proves
`Langlands.HarmonicAnalysis.LieAlgebraNilpotentOrbitalHomogeneityStatement.{u, v}`.
For every compatible quotient measure in the statement, the nilpotent orbital
distribution satisfies

```text
μ_N(f_{t²}) = |t|^d μ_N(f),   f_{t²}(X) = f(t⁻² • X),
d = finrank F A − finrank F (Subalgebra.centralizer F {N}).
```

The lemma `subgroupNilpotentOrbitalHomogeneityOfConjugator` proves this formula
for an orbital measure restricted to an open normal subgroup orbit whenever
the subgroup contains a unit `u` satisfying `u N u⁻¹ = t² • N`. Conjugation by `u`
induces an automorphism
`α` of `G = Aˣ` preserving the group centralizer `H` of `N`. The proof identifies
`H` with the units of the associative centralizer by a continuous group
isomorphism `centralizerUnitsEquiv`. The topologies on the algebra and its
centralizer are their module topologies. The unit charts supply local
compactness and second countability on `G`, and `H` is closed in `G` by the
commutation equation. The Haar measures in the statement consequently have the
regularity used in the quotient change of variables.

The comparison `mulEquivHaarChar_units_eq_det` computes the ambient modulus as
one, since the determinant of conjugation on `A` has square one by the invariant
trace pairing. The same comparison on the associative centralizer and
`det_conjugationCentralizer_sq` give the modulus of the restriction of `α` to `H`
as `|t|^d`, where `|t| = distribHaarChar F t`. The passage from squared
determinants to moduli uses multiplicativity and nonnegativity of the field
Haar character.

On the left quotient, let `φ(Hg) = Hugu⁻¹`. The theorem
`IsCompatible.map_quotientAutomorphism` gives
`Measure.map φ ν = |t|^d • ν`, using the ratio of the subgroup modulus to the
ambient modulus. The preimage of the orbit cell under `φ` is the cell itself
because membership in `HΓ` is preserved by multiplication on either side by
elements of `Γ`. Restricting the measure equality to this cell gives the same
modulus. Right translation by `u` preserves the restricted measure by
`measurePreserving_rightTranslate_restrict_subgroupOrbitCell`. The composition
sends `Hg` to `Hug`, where the orbital integrand evaluates to
`f(g⁻¹u⁻¹Nu g) = f(t⁻² • (g⁻¹Ng))`. Changing variables by `φ` and then using
right invariance gives the identity for the restricted quotient measure.
For the full group, `nilpotentScalarConjugation` supplies the unit `u`, and
the orbit cell is the whole quotient.

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*,
with notes by S. DeBacker and P. J. Sally, Jr. (1999), Lemma 3.2, printed
pp. 18–19 (PDF pp. 33–34), obtains square dilation by conjugation and computes
the change of measure from the centralizer modulus. The Lean proof uses the
scalar-conjugacy theorem for associative algebras and the trace form determinant
calculation on the tangent quotient. The latter uses the alternating form of
Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie algebras* (2005),
§17.3. Kottwitz's Lemma 17.2, printed p. 461 (PDF p. 473), uses the convention
`f_β(X) = f(β • X)`, so its factor `|α|^(−dim O)` for `β = α²` gives the
displayed factor when `α = t⁻¹`.
