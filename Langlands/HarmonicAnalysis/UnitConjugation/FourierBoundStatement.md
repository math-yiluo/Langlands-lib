# Harish-Chandra's Theorem 4.4: local boundedness on the Lie algebra of `Aˣ`

The module `Langlands.HarmonicAnalysis.UnitConjugation.FourierBoundStatement` states, as the
proposition `Langlands.HarmonicAnalysis.LieAlgebraFourierBoundStatement.{u, v}`, clauses (1)
and (3) of Harish-Chandra's Theorem 4.4 for the Lie algebra `A` of the unit group of a
finite-dimensional semisimple algebra over a nonarchimedean local field of characteristic zero:
the Fourier transform of a conjugation-invariant distribution supported in the closure of the
saturation of a compact set is given by a locally integrable function `Θ`, and `|η|^{1/2} Θ` is
bounded on every compact set. The statement is **not** proved here.

## Statement

`LieAlgebraFourierBoundStatement.{u, v}` has the same binders as
`Langlands.HarmonicAnalysis.LieAlgebraFourierRegularityStatement`
(`Langlands.HarmonicAnalysis.UnitConjugation.FourierRegularityStatement`). It quantifies over

- a field `F : Type u` with `[ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]`: a nonarchimedean local field of characteristic
  zero;
- `A : Type v` with `[Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A]`: a
  finite-dimensional semisimple associative `F`-algebra with its module topology and Borel
  σ-algebra. Its topological ring structure is Mathlib's `IsModuleTopology.isTopologicalRing`,
  bound with `haveI` inside the statement;
- `ψ : UnitaryAdditiveCharacter F`, a nontrivial continuous unitary character;
- `B : LinearMap.BilinForm F A` with `hB : IsInvariantPairing B`: symmetric, nondegenerate and
  invariant under conjugation by `Aˣ`;
- `μ : AdditiveHaarMeasure A`, the Library's additive Haar measure (any normalization);
- a compact `ω ⊆ A` and `T ∈ invariantSupportedIn ω`, that is `T` invariant under conjugation by
  `Aˣ` and supported in the closure of `⋃_u u ω u⁻¹` (Harish-Chandra's `J(ω)`).

The claim: there is one function `Θ : A → ℂ` such that

1. `LocallyIntegrable Θ μ.measure`;
2. `distributionFourier ψ hB.isSymm hB.nondegenerate μ T f = ∫ X, Θ X * f X ∂μ.measure` for
   every Schwartz–Bruhat function `f : SchwartzBruhat A`, where the left side is `T(f̂)` with
   `f̂(Y) = ∫ ψ(B(Y, X)) f(X) dμ(X)` (`Langlands.HarmonicAnalysis.UnitConjugation.PairingFourier`);
3. for every compact `K ⊆ A` there is a real `C` with

   `‖Θ X‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (adjointEta F X)) ≤ C`

   for **every** `X ∈ K`.

Here `adjointEta F X` (`Langlands.HarmonicAnalysis.UnitConjugation.RegularSet`) is
Harish-Chandra's `η(X)`, the coefficient of `t^ℓ` in `det(t - ad X)` with `ℓ = lieAlgebraRank F A`
the rank of `A` as a Lie algebra under the commutator bracket and `ad X : Y ↦ X Y - Y X`.
`LocalField.residueNormalizedAbsoluteValue F` (`Langlands.LocalField.ResidueNormalization`) is the
normalized absolute value of `F`: a uniformizer has absolute value `q⁻¹`, `q` the cardinality of
the residue field (`LocalField.residueNormalizedAbsoluteValue_uniformizer`). The weight
`Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (adjointEta F X))` is the value at `X` of
`UnitConjugation.adjointEtaWeight F`
(`Langlands.HarmonicAnalysis.UnitConjugation.SliceDiscriminantFactor`), which is written through
the additive Haar modulus of `F`; the two agree by
`UnitConjugation.absE_toReal_eq_residueNormalizedAbsoluteValue`.

The universes of `F` and `A` are independent. As in `LieAlgebraFourierRegularityStatement`,
quantifying over every `ψ`, `B` and `μ` is Harish-Chandra's statement for fixed choices.

### The bound holds at every point of `K`

The function `Θ` of clause 2 is determined only up to a `μ`-null set. Harish-Chandra's `F` is
locally constant on the open regular set `g' = {η ≠ 0}` (clause (2) of the theorem, not stated
here), which fixes its values on `g'`; outside `g'` the weight `|η|^{1/2}` vanishes, so the bound
there holds for every `C ≥ 0`. Asking the bound at every point of `K` for one function `Θ` is
therefore the content of clause (3) "`|η|^{1/2} F` is locally bounded on `g`": on the locally
compact space `A`, a function is bounded on a neighbourhood of every point exactly when it is
bounded on every compact set. Given only an almost-everywhere bound on each compact set, one
obtains a `Θ` satisfying clause 3 everywhere by changing it on a null set (for instance setting
it to `0` where it exceeds the bound for the compact sets of a countable exhaustion
`K₁ ⊆ int K₂ ⊆ K₂ ⊆ ⋯` of `A`), which does not affect clauses 1 and 2.

### The absolute value

Harish-Chandra's absolute value on `Ω` is the normalized one: in §7 (printed p. 42, PDF p. 57)
he fixes `ϖ ∈ Ω^×` with `|ϖ| = q^{-1}`, `q` the number of elements of the residue field, the
convention of `LocalField.residueNormalizedAbsoluteValue`. The exponent `1/2` refers to this
normalization. Replacing `|·|` by its power `|·|^s` (`s > 0`) multiplies the weight by
`|η|^{(s-1)/2}`. Since `η` is a polynomial function, `|η|` is bounded on compact sets, so for
`s ≥ 1` the bound for `|·|^s` follows from clause 3; for `s < 1` it is a stronger assertion that
clause 3 does not imply. `Langlands.BaseChange.CompactCharacterDiscriminantBoundStatement`
weights characters on `GL_n(F)` with the same normalized absolute value.

## Scope: unit groups of semisimple algebras

`Aˣ` is the group of `F`-points of the connected reductive group `GL₁(A)`, and `A` with the
commutator bracket is its Lie algebra, with the adjoint action `X ↦ u X u⁻¹`. By Wedderburn–Artin
`A` is a finite product of matrix algebras `M_{d_i}(D_i)` over finite-dimensional division
`F`-algebras `D_i`. The class contains the Lie algebras that arise by descent from `GL_n(F)` and
from its inner forms `GL_m(D)`: the centralizer of a semisimple element there is the unit group
of a semisimple algebra. See the Markdown of `LieAlgebraFourierRegularityStatement` for a
discussion of this scope.

## Source

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, with notes by
S. DeBacker and P. J. Sally, Jr., University Lecture Series 16, AMS, 1999, source ID
`harish-chandra-1999-admissible-invariant-distributions`, SHA-256
`d68d7fde0036e7236eaf84d356b1d793bd15b0109d1aaf5787ca4bf47fe6bb19` (PDF page = printed page
+ 15).

- Introduction, printed pp. 1–2 (PDF pp. 16–17): `Ω` a p-adic field, assumed of characteristic
  zero, with residue field of `q` elements; `G` the group of rational points of a connected
  reductive group, `g` its Lie algebra with the adjoint action; `J`, `J(ω)`; the invariant form
  `B`, the character `χ ≠ 1`, the Haar measure `dX`, `f̂(Y) = ∫ χ(B(Y, X)) f(X) dX` and
  `T̂(f) = T(f̂)`; "Let `ℓ` denote the (absolute) rank of `g`. For `X ∈ g`, let `η_g(X)` denote
  the coefficient of `t^ℓ` in the polynomial `det(t - ad X)`".
- Theorem 4.4 (Theorem 3 of the original), stated on printed p. 2 (PDF p. 17) and printed p. 31
  (PDF p. 46): "Let `ω` be a compact subset of `g` and `T` an element in `J(ω)`. Then there
  exists a locally summable function `F` on `g` with the following properties. (1)
  `T̂(f) = ∫_g F(X) f(X) dX` for all `f ∈ D`. (2) `F` is locally constant on `g'`. (3)
  `|η|^{1/2} F` is locally bounded on `g`."
- The proof on printed p. 31 begins "This proof does not prove (3)". Remark 4.5 (printed p. 32,
  PDF p. 47): once Theorem 1.1 is proved completely, the proof gives that `|η|^{1/2} T̂` is
  locally bounded on `g`. Corollary 6.2 (printed p. 38, PDF p. 53) records it: "Let `ω` be a
  compact subset of `g`. Then, for all `T ∈ J(ω)`, the function `|η|^{1/2} T̂` is locally
  bounded on `g`", with proof "See Remark 4.5", assuming Theorem 6.1 (Theorem 11 of the
  original, printed p. 38): for a regular orbit `O` in `g`, `|η|^{1/2} μ̂_O` is locally bounded
  on `g`. Sections 6 and 7 prove Theorem 6.1 by induction on `dim G`.

This statement is clauses (1) and (3), with the local summability of `F`. The Library's
`LocallyIntegrable` (integrable on a neighbourhood of every point) is local summability on the
locally compact space `A`.

## Use

The group analogue is Harish-Chandra's Theorem 16.3 (Theorem 1 of the original, printed p. 75,
PDF p. 90): the character `Θ_π` of an admissible irreducible representation is locally summable
and `|D_G|^{1/2} Θ_π` is locally bounded on `G`. Its specialization to `GL_n` is
`Langlands.BaseChange.CompactCharacterDiscriminantBoundStatement`. The source deduces it in §21
(printed pp. 84–86, PDF pp. 99–101) by semisimple descent: near a semisimple element `γ` with
centralizer `M` and centralizer Lie algebra `m`, the character satisfies `θ(γ exp Y) = θ₀(Y)` for
`Y` near `0` in `m`, and `θ₀` coincides near `0` with the Fourier transform of an `M`-invariant
distribution on `m` whose support is compact modulo conjugation (Howe's theory, Corollary 11.4),
to which Theorem 4.4 applies on `m`; "Let `O` be a `G`-orbit in `G`. Then the closure of `O`
contains a semisimple element `γ`. Theorem 16.3 is a consequence of this fact." For the
discriminants: `Ad(γ exp Y)` preserves `m` and its complement `q = (Ad(γ) - 1)g`, on which
`Ad(γ) - 1` is invertible, so near `Y = 0` the absolute value of `D_G(γ exp Y)` is `|η_m(Y)|`
times a factor bounded above and below by positive constants.

## Not stated here

Clause (2) of Theorem 4.4 (local constancy on the regular set), Theorem 6.1 for a single regular
orbit, Howe's finiteness theorem and the local expansion by nilpotent orbital integrals
(Theorem 5.11).
