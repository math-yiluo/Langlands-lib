# Harish-Chandra's Theorem 6.1: `|η|^{1/2} μ̂_O` is locally bounded for a regular orbit

The module `Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierBoundStatement`
states, as the proposition `Langlands.HarmonicAnalysis.RegularOrbitalFourierBoundStatement.{u, v}`,
Harish-Chandra's Theorem 6.1 for the Lie algebra `A` of the unit group `Aˣ` of a
finite-dimensional semisimple algebra over a nonarchimedean local field of characteristic zero:
the Fourier transform of the orbital distribution of a regular element is given by a locally
integrable function `Θ` such that `|η|^{1/2} Θ` is bounded on every compact set. This is the
local boundedness clause of Theorem 1.1 that
`Langlands.HarmonicAnalysis.RegularOrbitalFourierRegularityStatement` leaves out. The statement
is **not** proved here.

## Statement

`RegularOrbitalFourierBoundStatement.{u, v}` has the binders of
`RegularOrbitalFourierRegularityStatement`
(`Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierRegularityStatement`). It
quantifies over

- a field `F : Type u` with `[ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]`: a nonarchimedean local field of characteristic
  zero;
- `A : Type v` with `[Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A]`: a
  finite-dimensional semisimple associative `F`-algebra with its module topology and Borel
  σ-algebra; its topological ring structure is Mathlib's `IsModuleTopology.isTopologicalRing`,
  bound with `haveI` inside the statement;
- a Borel σ-algebra on `Aˣ` (`[MeasurableSpace Aˣ] [BorelSpace Aˣ]`);
- `ψ : UnitaryAdditiveCharacter F`, a nontrivial continuous unitary character;
- `B : LinearMap.BilinForm F A` with `hB : IsInvariantPairing B`: symmetric, nondegenerate and
  invariant under conjugation by `Aˣ`;
- `μ : AdditiveHaarMeasure A`, the Library's additive Haar measure (any normalization);
- a regular `X ∈ regularSet F A` (Harish-Chandra's `g'`, defined in
  `Langlands.HarmonicAnalysis.UnitConjugation.RegularSet` by `η(X) ≠ 0`);
- a Borel σ-algebra on the coset space `LeftQuotient (conjugationCentralizer X)` and, for the
  centralizer `C = conjugationCentralizer X` of `X` in `Aˣ`, a Haar measure `μG` on `Aˣ`, a Haar
  measure `μH` on `C` that is also right-invariant, and a quotient measure `ν` on `C \ Aˣ` with
  `QuotientIntegration.IsCompatible C μG μH ν`;
- the convergence premise `hconv : OrbitalIntegralConverges X ν`.

The claim: there is one function `Θ : A → ℂ` such that

1. `LocallyIntegrable Θ μ.measure`;
2. `distributionFourier ψ hB.isSymm hB.nondegenerate μ (orbitalDistribution X ν hconv) f =
   ∫ Y, Θ Y * f Y ∂μ.measure` for every Schwartz–Bruhat function `f`: `μ̂_X(f) = μ_X(f̂)`
   with `μ_X(f) = ∫_{C \ Aˣ} f(g⁻¹ X g) dν(C g)` and `f̂(Y) = ∫ ψ(B(Y, Z)) f(Z) dμ(Z)`;
3. for every compact `K ⊆ A` there is a real `C` with

   `‖Θ Y‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (adjointEta F Y)) ≤ C`

   for **every** `Y ∈ K`.

Clauses 1 and 2 are the claim of `RegularOrbitalFourierRegularityStatement`; clause 3 is the
weight of `Langlands.HarmonicAnalysis.LieAlgebraFourierBoundStatement`
(`Langlands.HarmonicAnalysis.UnitConjugation.FourierBoundStatement`). There `adjointEta F Y` is
Harish-Chandra's `η(Y)`, the coefficient of `t^ℓ` in `det(t - ad Y)` with `ℓ` the rank of `A`
as a Lie algebra under the commutator bracket, and `LocalField.residueNormalizedAbsoluteValue F`
(`Langlands.LocalField.ResidueNormalization`) is the normalized absolute value of `F`, under
which a uniformizer has absolute value `q⁻¹`, `q` the cardinality of the residue field.
Harish-Chandra fixes this normalization in §7 (printed p. 42, PDF p. 57: `|ϖ| = q^{-1}`).

As for `LieAlgebraFourierBoundStatement`, the bound is asked at every point of `K` for one
function `Θ`. The function of clause 2 is determined up to a `μ`-null set; Harish-Chandra's
`μ̂_O` is locally constant on the open set `g' = {η ≠ 0}` (Theorem 1.1), which fixes its values
there, and outside `g'` the weight vanishes. On the locally compact space `A`, a function is
bounded on a neighbourhood of every point exactly when it is bounded on every compact set, so
clause 3 is Harish-Chandra's "`|η|^{1/2} μ̂_O` is locally bounded on `g`".

## Source

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, with notes by
S. DeBacker and P. J. Sally, Jr., University Lecture Series 16, AMS, 1999, source ID
`harish-chandra-1999-admissible-invariant-distributions` (PDF page = printed page + 15):

- Introduction, printed pp. 2–3 (PDF pp. 17–18): the invariant form `B`, the character `χ ≠ 1`,
  the Haar measure `dX`, `f̂(Y) = ∫ χ(B(Y, X)) f(X) dX`, `η` and `g'`; for an orbit `O` and
  `X₀ ∈ O`, `μ_O(f) = ∫_{G/C_G(X₀)} f(x.X₀) dx*`, unique up to a positive factor.
- §1, printed p. 5 (PDF p. 20), Theorem 1.1 (Theorem 8): for `H₀` in `h' = h ∩ g'`, "The
  distribution `f ↦ φ_{f̂}(H₀)` for `f ∈ D` is a locally summable function on `g` which is
  locally constant on `g'`. Let `F` denote this function. Then `|η|^{1/2} F` is locally bounded
  on `g`." Here `φ_f(H) = |η(H)|^{1/2} ∫_{G/A} f(x.H) dx*` with `A` the split component of the
  Cartan subgroup of `h`.
- §6, printed p. 38 (PDF p. 53): "In order to complete the proof of Theorem 1.1, it remains to
  verify the following result. **Theorem 6.1** (Theorem 11). Let `O` be a regular orbit in `g`.
  Then the function `|η|^{1/2} μ̂_O` is locally bounded on `g`." The text continues: "We have
  already proved that `μ̂_O` is a locally summable function on `g` that is locally constant on
  `g'`."

Correspondence with the statement:

- `G = Aˣ`, `g = A` with the adjoint action `X ↦ u X u⁻¹`, and `O` the orbit of the regular
  element `X`.
- The Library's orbital distribution integrates over the left coset space `C \ Aˣ`; the map
  `C g ↦ g⁻¹ C` identifies it with Harish-Chandra's `G/C_G(X)`
  (`Langlands.HarmonicAnalysis.UnitConjugation.OrbitalDistribution`). So `orbitalDistribution X
  ν hconv` is `μ_O` for one choice of the invariant measure, and `μ̂_X` is `μ̂_O` up to a positive
  factor; changing `ν`, `μ` or the choices of `ψ` and `B` admitted by the source changes `Θ`
  accordingly, and the source theorem holds for each such choice.
- With `h` the centralizer of `X` in `g` and `H₀ = X`, `φ_{f̂}(X) = |η(X)|^{1/2} vol(C/A_h)
  μ_X(f̂)` with a positive constant factor (`C/A_h` is compact), so Theorem 6.1 is the last
  sentence of Theorem 1.1.
- The Library's `LocallyIntegrable` (integrable on a neighbourhood of every point) is local
  summability on the locally compact space `A`.

The source proves Theorem 6.1 in §6–§7 by induction on `dim G`: for non-elliptic orbits by
parabolic descent (Lemma 6.4, from Corollary 1.14), and for elliptic orbits through the
equivalent Theorem 6.5 (Lemma 6.6), the local expansion by nilpotent orbital integrals
(Theorem 5.11) near non-central semisimple elements (§6.2) and the analysis of §7 near the
center. The induction runs over the centralizers of semisimple elements and the Levi subgroups
of `G`; for `G = Aˣ` these are again unit groups of finite-dimensional semisimple algebras over
`F`.

## Use

In Harish-Chandra's text the theorem gives Corollary 6.2 (printed p. 38): for a compact
`ω ⊆ g` and `T ∈ J(ω)`, the function `|η|^{1/2} T̂` is locally bounded on `g`, with proof "See
Remark 4.5". Remark 4.5 (printed p. 32, PDF p. 47) observes that the proof of Theorem 4.4
writes `T̂` on each compact open set as a finite linear combination of the `μ̂_O` of regular
orbits `O`, so the local boundedness of each `|η|^{1/2} μ̂_O` gives that of `|η|^{1/2} T̂`.
For unit groups this is clause 3 of `LieAlgebraFourierBoundStatement`.
