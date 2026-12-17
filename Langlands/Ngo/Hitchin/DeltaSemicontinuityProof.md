# Proof of Ngô 5.6.2 and 5.6.5

The theorem `Langlands.Ngo.Hitchin.deltaAntitoneOnStrata` proves
`DeltaAntitoneOnStrataStatement` (module `Langlands.Ngo.Hitchin.DeltaSemicontinuity`),
in the universes `u v w z` of the statement. Source: B. C. Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), 5.6.2 and 5.6.5, printed
pp. 100–101, `ngo-2010-fundamental-lemma-published`.

## Statement

In the setting of `DeltaConstantOnStrataStatement`, let \(E\) be a commutative group
scheme over the pointed base with smooth structure morphism and \(n\) a natural number
such that at every geometric point the abelian rank of the fibre of \(E\) plus the value
of `cameralDelta` at the image point equals \(n\). Then, writing \(\delta\) for the
function `deltaAtPoint` on the points of the pointed base:

- for every \(m\), the set \(\{y \mid m \le \delta(y)\}\) is closed and the set
  \(\{y \mid \delta(y) = m\}\) is locally closed (5.6.2);
- for every universal simultaneous normalization over a scheme \(N\) and every radicial
  stratification of the projection of the pointed space of simultaneous normalizations,
  \(\delta\) is the stratum label followed by an antitone function of the strata (5.6.5).

## Proof

The proof is a single application of three theorems of the Library:

- `Langlands.Ngo.Hitchin.deltaAntitoneOnStrataReduction`
  (module `Langlands.Ngo.Hitchin.DeltaSemicontinuityReductionProof`) proves
  `DeltaAntitoneOnStrataReduction`: `ChevalleyRankSemicontinuityStatement.{u}` and
  `DeltaConstantOnStrataStatement.{u, v, w, z}` together imply
  `DeltaAntitoneOnStrataStatement.{u, v, w, z}`. Following Ngô, the closedness of
  \(\{m \le \delta\}\) comes from the lower semicontinuity of the abelian rank of \(E\)
  (its complement is the open locus where the abelian rank is at least \(n + 1 - m\)),
  local closedness of \(\{\delta = m\}\) follows, and the antitonicity on the strata comes
  from the constancy of \(\delta\) on each stratum together with the closure relation
  between the strata.
- `Langlands.AbelianScheme.chevalleyRankSemicontinuity`
  (module `Langlands.AbelianScheme.ChevalleyRankSemicontinuityProof`) proves
  `ChevalleyRankSemicontinuityStatement` (Ngô, Lemme 5.6.3).
- `Langlands.Ngo.Hitchin.deltaConstantOnStrata`
  (module `Langlands.Ngo.Hitchin.DeltaConstancyProof`) proves
  `DeltaConstantOnStrataStatement` (Ngô, Lemme 5.6.1).

The theorem is `deltaAntitoneOnStrataReduction chevalleyRankSemicontinuity
deltaConstantOnStrata`. It depends on the axioms `propext`, `Classical.choice` and
`Quot.sound` only.
