# The compact Cartan character formula from the parametrization of discrete series

The module
`Langlands.Representation.RealReductive.DiscreteSeriesCompactCartanCharacterReductionProof`
proves `DiscreteSeriesCompactCartanCharacterReductionStatement`: for every linear
real reductive group `R`, the parametrization of the discrete series of a
connected `⁰G` (`DiscreteSeriesParametrizationStatement R`) implies Harish-Chandra's
character formula on a compact Cartan subgroup for the discrete series of `G`
modulo `A_G` (`DiscreteSeriesCompactCartanCharacterStatement R`).

The theorem `discreteSeriesCompactCartanCharacterReduction_of_transfer` derives the
reduction statement from two statements about the passage from `G` to `⁰G`:
`CompactCentreTraceTransferStatement` (representations, test functions and traces)
and `CompactCentreTemperedStatement` (discrete series under restriction), taken as
hypotheses. The theorem `discreteSeriesCompactCartanCharacterReduction` proves the
reduction statement itself, by applying it to the Library's proofs of these two
statements: `compactCentreTraceTransfer` (module
`Langlands.Representation.RealReductive.CompactCentreTraceTransferProof`) and
`compactCentreTempered` (module
`Langlands.Representation.RealReductive.CompactCentreTemperedProof`).

## The proof

Fix `R` of inner type with `⁰G` connected, Borel measurable structures on
`R.zeroGroup` (from the reduction statement) and on `S.zeroGroup`, where
`S = R.zeroReductive hR` is the real reductive structure on `⁰G` (from the
conclusion `DiscreteSeriesCompactCartanCharacterStatement`), a Haar measure
\(\mu\) on `⁰G`, a compact Cartan subalgebra \(\mathfrak t\) of `S`, a
continuous character \(\eta\) of `A_G` with values in \(\mathbb C^\times\), and an
irreducible discrete series \(\pi\) of `G` modulo `A_G` on which `A_G` acts by
\(\eta^{-1}\).

1. `CompactCentreTraceTransferStatement` is applied to the character \(\eta\)
   followed by the inclusion \(\mathbb C^\times \to \mathbb C\), which is
   continuous because \(\eta\) is. Its clause (o) gives
   `S.zeroGroup = ⊤` and `S.splitComponent = ⊥`. The inclusion
   `S.zeroGroup → R.zeroGroup` is then an isomorphism of topological groups.
   Since both groups carry their Borel structures, it is a measurable embedding,
   and its inverse is measurable. The push-forward of \(\mu\) along the inverse is
   a Haar measure \(\mu_0\) on `S.zeroGroup` whose image under the inclusion is
   \(\mu\).
2. The restriction \(\delta = \pi|_{{}^0G}\) is irreducible by clause (b) of
   `CompactCentreTraceTransferStatement`, and it is in the discrete series of
   `S` for \(\mu_0\) by `CompactCentreTemperedStatement`.
3. Clause (i) of `DiscreteSeriesParametrizationStatement` gives a parameter
   \(\lambda\) with `S.IsDiscreteSeriesOfParameter 𝔱 λ μ₀ δ`. Its last conjunct
   supplies a character \(\eta_0\) of the split component of `S` and a function
   \(\Theta_0\) on `S.zeroGroup` that is a regular character of \(\delta\) and
   satisfies the character formula. Since `S.splitComponent = ⊥`, \(\eta_0\) is
   trivial. Clause (iv) gives the infinitesimal character of the Harish-Chandra
   module of \(\delta\).
4. The character of \(\pi\) is \(\Theta(g) = \Theta_0(g)\) for \(g \in {}^0G\),
   read through the inverse of the inclusion. On `S.zeroGroup` it is
   \(\Theta_0\), which gives the character formula.
   - Continuity on the regular set of `G`: by `isRegular_zeroReductive_iff` of the
     module `Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant`,
     \(g \in {}^0G\) is regular for `G` exactly when it is regular for `S`.
   - Integrability and the trace: for \(f\) in `TestFunction R η`, its restriction
     to `⁰G` lies in `TestFunction S 1` by clause (c) of
     `CompactCentreTraceTransferStatement`. Integrals over `⁰G` for \(\mu\) are
     integrals over `S.zeroGroup` for \(\mu_0\), because the inclusion is a
     measurable embedding that carries \(\mu_0\) to \(\mu\). The trace of
     \(\delta\) at \(f|_{{}^0G}\) over `S.zeroGroup` is the trace of \(\pi\) at
     \(f\) over `⁰G`, by the last part of clause (c).

## Sources

The semisimple formula and parametrization behind the premise
`DiscreteSeriesParametrizationStatement` are Harish-Chandra, *Discrete Series for
Semisimple Lie Groups II. Explicit Determination of the Characters* (1966), §41,
Theorem 16, printed p. 96, for an acceptable semisimple group (§39, printed p. 90).
The implication for a general linear real reductive group, from that premise to
`DiscreteSeriesCompactCartanCharacterStatement`, is the reduction implemented here.
It is the standard passage from `G` to `⁰G`, assembled from the statements it uses.
Their Markdown pages cite the literature behind each step:
`CompactCentreTraceTransferStatement` (Clozel–Delorme, *Pseudo-coefficients et
cohomologie des groupes de Lie réductifs réels*, 1985, last remark, printed p. 387;
Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, 1992, (4.1), printed p. 660), `CompactCentreTemperedStatement`,
`DiscreteSeriesParametrizationStatement` and
`DiscreteSeriesCompactCartanCharacterStatement`.
