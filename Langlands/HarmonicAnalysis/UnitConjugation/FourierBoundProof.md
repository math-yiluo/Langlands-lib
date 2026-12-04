# Harish-Chandra's Theorem 4.4: local boundedness on the Lie algebra of `Aˣ`, proof

The module `Langlands.HarmonicAnalysis.UnitConjugation.FourierBoundProof` proves the
proposition `Langlands.HarmonicAnalysis.LieAlgebraFourierBoundStatement.{u, v}` of
`Langlands.HarmonicAnalysis.UnitConjugation.FourierBoundStatement` as the theorem
`Langlands.HarmonicAnalysis.lieAlgebraFourierBound`. The statement is used unchanged, no
hypothesis is added, and the universes `u` of the field and `v` of the algebra are independent.

The statement: let `F` be a nonarchimedean local field of characteristic zero and `A` a
finite-dimensional semisimple `F`-algebra with its module topology and Borel σ-algebra; `A` may
be a finite product and its simple factors need not be split. Let `ψ` be a nontrivial continuous
unitary character of `F`, `B` a symmetric nondegenerate bilinear form on `A` invariant under
conjugation by `Aˣ`, `μ` an additive Haar measure on `A` and `ω ⊆ A` a compact set. For every
distribution `T` on `A` (a linear functional on the Schwartz–Bruhat functions) which is invariant
under conjugation and supported in the closure of `⋃_u u ω u⁻¹`, there is one function
`Θ : A → ℂ` such that

1. `Θ` is locally integrable for `μ`;
2. `T̂(f) = ∫ Θ(X) f(X) dμ(X)` for every Schwartz–Bruhat function `f`, where `T̂(f) = T(f̂)` and
   `f̂(Y) = ∫ ψ(B(Y, X)) f(X) dμ(X)`;
3. for every compact `K ⊆ A` there is a real `C` with `‖Θ(X)‖ |η(X)|^{1/2} ≤ C` for every
   `X ∈ K`. Here `η(X) = adjointEta F X` is the coefficient of `t^ℓ` in `det(t - ad X)`, `ℓ` the
   rank, and `|·|` is the normalized absolute value
   `LocalField.residueNormalizedAbsoluteValue F`, under which a uniformizer has absolute value
   `q⁻¹`.

## Source

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, with notes by
S. DeBacker and P. J. Sally, Jr., University Lecture Series 16, AMS, 1999, source ID
`harish-chandra-1999-admissible-invariant-distributions` (PDF page = printed page + 15), for
`G = Aˣ` and its Lie algebra `A`:

- §4, Theorem 4.4 (Theorem 3), printed p. 31, clauses (1) and (3);
- Remark 4.5, printed p. 32: once Theorem 1.1 is proved completely, the proof of Theorem 4.4
  shows that `|η|^{1/2} T̂` is locally bounded on `g`;
- §6, printed p. 38: Theorem 6.1 (`|η|^{1/2} μ̂_O` is locally bounded on `g` for every regular
  orbit `O`) and Corollary 6.2 (for compact `ω` and `T ∈ J(ω)`, `|η|^{1/2} T̂` is locally
  bounded on `g`), proved by "See Remark 4.5".

The module does not prove clause (2) of Theorem 4.4.

## Proof

The theorem is the term

`lieAlgebraFourierBoundReduction regularOrbitalFourierBound`.

- `lieAlgebraFourierBoundReduction` (module
  `Langlands.HarmonicAnalysis.UnitConjugation.FourierBoundReduction`) proves
  `LieAlgebraFourierBoundReductionStatement.{u, v}`, the implication
  `RegularOrbitalFourierBoundStatement.{u, v} → LieAlgebraFourierBoundStatement.{u, v}`. It is
  the derivation of Corollary 6.2 from Theorem 6.1 through Remark 4.5. Lemma 4.3
  (`lieAlgebraConjugationDomain`) places `ω` in a clopen conjugation-invariant set `D` inside
  the saturation of a compact set. On the test functions supported in one coset of a compact
  open subgroup, `T̂` agrees with the Fourier transform of a finite linear combination of
  orbital distributions of regular elements of `D`. This is Corollary 4.2, from Howe's
  finiteness theorem `lieAlgebraHoweFiniteness` and Theorem 3.1
  `lieAlgebraRegularOrbitalDensity`. The weighted densities of these orbital distributions are
  combined linearly on each coset, and the densities on the cosets are glued into one function
  `Θ` with the bound on every compact set.
- `regularOrbitalFourierBound` (module
  `Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierBoundProof`) proves
  `RegularOrbitalFourierBoundStatement.{u, v}`, Harish-Chandra's Theorem 6.1 for unit groups.
  For a regular `X ∈ A`, the Fourier transform of the orbital distribution of `X` is given by a
  locally integrable function `Θ` with `‖Θ‖ |η|^{1/2}` bounded on every compact set. It holds
  for all Haar and quotient measures for which the orbital integral converges.

Both theorems are in the Library at universes `{u, v}` with no hypothesis, and their Markdown
pages describe their proofs. The compiled theorem depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`.
