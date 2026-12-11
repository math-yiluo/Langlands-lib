# Criteria for the triviality of the modular character

Let \(G\) be a locally compact, second-countable topological group. Mathlib's
`MeasureTheory.Measure.modularCharacter` is the homomorphism \(\Delta : G\to\mathbb R_{>0}\)
with \((\cdot\, g)_*\mu=\Delta(g)\,\mu\) for every left Haar measure \(\mu\). This file collects
general criteria for \(\Delta(g)=1\). It is used to show that the unramified unitary similitude
groups are unimodular (`Langlands.BaseChange.Unitary.SimilitudeUnimodular`). Triviality on a
compact open subgroup is the Library lemma `Langlands.Haar.modularCharacter_eq_one_of_mem_compactOpen`.

## Statements

All statements are in the namespace `Langlands.ModularCharacter` and assume
`[IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]`.

- `map_mul_right_eq_smul μ g`: for a Haar measure \(\mu\) on \(G\) (with its Borel structure),
  `Measure.map (· * g) μ = modularCharacter g • μ`.
- `modularCharacter_map α g`: for a topological group automorphism `α : G ≃ₜ* G`,
  \(\Delta(\alpha(g))=\Delta(g)\).
- `modularCharacter_eq_one_of_anti τ hτ hg`: if `τ : G ≃ₜ G` is a homeomorphism with
  \(\tau(xy)=\tau(y)\tau(x)\) for all \(x,y\) and \(\tau(g)=g\), then \(\Delta(g)=1\).
- `isMulRightInvariant_of_modularCharacter_eq_one h μ`: if \(\Delta\equiv1\), every Haar
  measure \(\mu\) on \(G\) is right invariant.

## Proof

The first statement unfolds Mathlib's definition of \(\Delta(g)\) as the Haar scalar factor
of \((\cdot\, g)_*\mu\) relative to \(\mu\) (`modularCharacterFun_eq_haarScalarFactor`)
and applies the uniqueness of Haar measure (`isMulLeftInvariant_eq_smul`).

For an automorphism \(\alpha\), put \(\nu=\alpha_*\mu\), again a Haar measure. Since
\(x\mapsto x\alpha(g)\) composed with \(\alpha\) equals \(\alpha\) composed with
\(x\mapsto xg\), the first statement gives \(\Delta(\alpha(g))\,\nu=\Delta(g)\,\nu\).
Evaluating on a compact set with nonempty interior, whose measure is positive and finite,
gives \(\Delta(\alpha(g))=\Delta(g)\).

For an anti-automorphism \(\tau\), the map \(\alpha(x)=\tau(x)^{-1}\) is a topological group
automorphism, since \(\tau\) commutes with inversion. If \(\tau(g)=g\), then
\(\Delta(g)=\Delta(\alpha(g))=\Delta(g^{-1})=\Delta(g)^{-1}\), so \(\Delta(g)^2=1\) and
\(\Delta(g)=1\) because \(\Delta(g)>0\).

The last statement is the first one with \(\Delta(g)=1\).
