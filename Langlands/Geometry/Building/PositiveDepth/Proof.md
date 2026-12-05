# The positive-depth consumer: proof

`positiveDepthConsumer` proves `PositiveDepthConsumerStatement` (module
`Langlands.Geometry.Building.PositiveDepth.Statement`) at every universe `u` and
without hypotheses. For parahoric building data `P` satisfying the apartment
axioms of an affine group `G` over a nonarchimedean local field `F`, the model
statements `hG`, `hZ`, `hU` and a point `x` of the apartment, it gives:

- (a), (c): for `0 < r ≤ s` satisfying one of the alternatives (1)–(3) of
  Kaletha–Prasad §13.5 (`MoyPrasadAlternative F G r s`), `P_{x,s}` is normal in
  `P_{x,r}`, the quotient `P_{x,r}/P_{x,s}` is finite and commutative and is
  isomorphic to `𝔤_{x,r}/𝔤_{x,s}` through a surjective homomorphism `φ` with
  kernel `P_{x,s}` (Kaletha–Prasad Theorem 13.5.1 (1)), and `ψ ↦ ψ ∘ φ` is a
  group isomorphism from the additive characters of `𝔤_{x,r}/𝔤_{x,s}` onto the
  characters of `P_{x,r}` trivial on `P_{x,s}`;
- (b), (d): the Lie filtration is periodic, and for every `r > 0` the graded
  quotient `P_{x,r}/P_{x,r+}` is isomorphic to `𝔤_{x,r}/𝔤_{x,r+}`, a
  finite-dimensional vector space over the residue field (Kaletha–Prasad §13.6),
  and for every nontrivial additive character `ψ̄` of the residue field,
  `Y ↦ (g ↦ ψ̄⟨Y, φ_r(g)⟩)` induces a bijection from `𝔤*_{x,-r}/𝔤*_{x,(-r)+}` onto
  the characters of `P_{x,r}` trivial on `P_{x,r+}`.

The page `PositiveDepth/Statement.md` states the proposition in full.

## Proof

The proof is a composition of theorems of the Library; it contains no new
mathematical argument. All names below are in the namespace
`Langlands.Geometry.Building` unless a namespace is written.

1. **The centralizer component over `K = F^ur`.**
   `minimalCongruentCentralizerUnramifiedIsomorphism_of_cases` (module
   `KPMinimalCongruentCentralizerUnramifiedOfCases`) derives
   `MinimalCongruentCentralizerUnramifiedIsomorphismStatement` (the
   `Aut(K/F)`-equivariant isomorphism `Z(K)_{x₀,r}/Z(K)_{x₀,s} ≅ 𝔷(K)_r/𝔷(K)_s`
   for the centralizer `Z = Z_G(S)` of the maximal split torus) from its two
   cases:
   - alternative (2), `MinimalCongruentCentralizerUnramifiedIntegerShiftCaseStatement`,
     proved by `minimalCongruentCentralizerUnramifiedIntegerShiftCase` (module
     `KPMinimalCongruentCentralizerUnramifiedIntegerShift`);
   - alternatives (1) and (3),
     `MinimalCongruentCentralizerUnramifiedDoubleDepthCaseStatement`, proved by
     `minimalCongruentCentralizerUnramifiedDoubleDepthCase` (module
     `KPMinimalCongruentCentralizerUnramifiedDoubleDepthProof`).
2. **Descent to `F`.** `minimalCongruentCentralizerIsomorphism_of_unramified`
   (module `KPMinimalCongruentCentralizerDescent`) turns the statement of step 1
   and `IntegralModel.LieLatticeDescentStatement`, proved by
   `Langlands.GroupScheme.IntegralModel.lieLatticeDescent` (module
   `Langlands.GroupScheme.IntegralModel.LieLatticeDescent`), into
   `MinimalCongruentCentralizerIsomorphismStatement`
   (`Z(F)_r/Z(F)_s ≅ 𝔷_r/𝔷_s`).
3. **The Moy–Prasad isomorphism.** `minimalCongruentMoyPrasadIsomorphismReduction`
   (module `KPMinimalCongruentMoyPrasadIsomorphismReductionProof`) proves
   `MinimalCongruentMoyPrasadIsomorphismStatement`
   (`P_{x,r}/P_{x,s} ≅ 𝔤_{x,r}/𝔤_{x,s}` under the alternatives of §13.5) from:
   - `moyPrasadIsomorphismStatement` (`MoyPrasadIsomorphismStatement`, module
     `KPMoyPrasadIsomorphismProof`), the isomorphism for supplied filtrations;
   - `minimalCongruentCentralizerAxioms` and
     `minimalCongruentCentralizerDoubleRoot` (modules
     `KPMinimalCongruentCentralizerAxiomsProof` and
     `KPMinimalCongruentCentralizerDoubleRootProof`), the axioms and the
     double-root condition of the minimal congruent centralizer filtration;
   - `moyPrasadLieSpan` (`MoyPrasadLieSpanStatement`, module
     `KPMoyPrasadLieSpanProof`), which identifies `𝔤_{x,r}` with the lattice
     spanned by the Lie filtration;
   - the centralizer component `MinimalCongruentCentralizerIsomorphismStatement`
     of step 2;
   - the root-block component `moyPrasadRootBlockIsomorphism` (module
     `MoyPrasadRootBlockIsomorphismProof`);
   - `centralizerModel`, `affineRootGroupModel` and `minimalCongruentOrder`
     (modules `KPCentralizerModelProof`, `KPAffineRootGroupModelProof` and
     `TorusFiltration.OrderProof`).
4. **The consumer.** `positiveDepthConsumerReduction` (module
   `PositiveDepth.ReductionProof`) proves `PositiveDepthConsumerReductionStatement`:
   `MinimalCongruentMoyPrasadIsomorphismStatement`, `MoyPrasadLieSpanStatement`,
   `MoyPrasadLiePeriodicStatement` and `MoyPrasadLieLeftContinuityStatement`
   imply `PositiveDepthConsumerStatement`. It is applied to the statement of
   step 3, `moyPrasadLieSpan`, `moyPrasadLiePeriodic` (module
   `KPMoyPrasadLiePeriodicProof`) and `moyPrasadLieLeftContinuity` (module
   `PositiveDepth.LeftContinuityProof`).

The theorem is a single term; it uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), registered as
`kaletha-prasad-2023-bruhat-tits-new-approach` (SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`), read with
the authors' corrections of 1 November 2024 (`kaletha-prasad-2024-corrections`):
Theorem 13.5.1 (1) and its proof, printed pp. 474–476 (PDF pp. 505–507), for
(a) and (c), including the descent from `F^ur` to `F` on printed pp. 475–476;
§13.6, printed p. 478 (PDF p. 509), for (b) and (d). The Lean proof follows the
structure of this argument only through the theorems it composes; the
correspondence of each step with the source is recorded on their pages.
