# Structure of the σ-lift of a supercuspidal representation

`Langlands.BaseChange.cuspidalSigmaLiftStructure` proves
`CuspidalSigmaLiftStructureStatement.{u, v, uV, uW}` for independent universes of the two
local fields and the two representation spaces.
[Statement](CuspidalSigmaLiftStructureStatement.md)

Let `F` be a nonarchimedean local field of characteristic zero. Let `E` be a nonarchimedean
local field that is an `F`-algebra with its `F`-module topology, and `σ` a generator of
`Gal(E/F)` making `E/F` cyclic of degree `l`. Let `n > 0` and let `π` be an irreducible
supercuspidal representation of `GL_n(F)`. Let `Π` be an irreducible admissible
representation of `GL_n(E)` that is a σ-lift of `π`, for an isomorphism `A : Π ≅ Π^σ` and a
constant `c`. Let `s` be the order of the stabilizer of the isomorphism class of `π` in
`K(E/F)`, the group of complex characters `κ` of `Fˣ` trivial on `N_{E/F}(Eˣ)`, acting by
`π ↦ (κ ∘ det) ⊗ π`. In Lean this stabilizer is `normTwistStabilizer E π`.

The theorem gives `s ∣ l`, and `n₁ > 0` with `s * n₁ = n`. It also gives an irreducible
supercuspidal `Π₁` of `GL_{n₁}(E)` with `Π₁ ≅ Π₁^{σ^i}` exactly when `s ∣ i`, and
`Π ≅ Π₁ × Π₁^σ × ⋯ × Π₁^{σ^{s-1}}` after the rank transport `GL_{s * n₁}(E) ≃* GL_n(E)`.

## Proof

The proof applies `cuspidalSigmaLiftStructure_from_selfPair` (module
`Langlands.BaseChange.CuspidalSigmaLiftStructureFromSelfPair`) to four theorems.

- `discreteSeriesSigmaLift.{u, v, uV, uW}` (module
  `Langlands.BaseChange.DiscreteSeriesSigmaLiftProof`) proves
  `DiscreteSeriesSigmaLiftStatement`. Every irreducible admissible essentially
  square-integrable representation of `GL_n(F)` has a σ-lift, and the lift is σ-discrete
  when the representation is square-integrable.
- `sigmaLiftUniqueness.{u, v, uV, uW, uW}` (module
  `Langlands.BaseChange.SigmaLiftUniqueness`) proves `SigmaLiftUniquenessStatement`.
  Two irreducible σ-lifts of the same representation are isomorphic. Both lift spaces are
  taken in the universe `uW`.
- `sigmaDiscreteSeriesOrbitDecomposition.{u, v, uW}` (module
  `Langlands.BaseChange.SigmaDiscreteSeriesOrbitDecompositionProof`) proves
  `SigmaDiscreteSeriesOrbitDecompositionStatement`. A σ-discrete representation is the
  product of the σ-conjugates of a square-integrable block.
- `sigmaLiftSelfPairLFactor.{u, v, uV, uW}` (module
  `Langlands.BaseChange.SigmaLiftSelfPairLFactor`) proves
  `SigmaLiftSelfPairLFactorStatement`. Over finite extensions of `ℚ_p`, it expresses the
  Rankin–Selberg self-pair L-factor of a σ-discrete lift as a product, over `K(E/F)`, of
  twisted self-pair L-factors of the lower square-integrable representation
  (Henniart–Lemaire II.4.6, Théorème (4)).

The conditional theorem first derives `DiscreteSigmaLiftOrbitIdentificationStatement` from
the self-pair identity. It then applies `cuspidalSigmaLiftStructure_of_normalized` (module
`Langlands.BaseChange.CuspidalSigmaLiftStructureReduction`) to existence, uniqueness, the
orbit decomposition and this identification. Its page describes the argument in full.
[Conditional theorem](CuspidalSigmaLiftStructureFromSelfPair.md)

**Rank one.** For `n = 1` the reduction applies `cuspidalSigmaLiftStructure_rankOne`
directly. Every element of `GL_1` is central, so Schur's lemma forces every character in the
stabilizer to be trivial. Thus `s = 1`, which divides `l`. The given lift is itself
supercuspidal and is the one-block orbit product.

**Higher rank.** For `n > 1` the argument runs as follows.

1. A real power of the absolute value of the determinant twists `π` to a square-integrable
   supercuspidal `π₀`. The twist does not change the stabilizer.
2. Existence gives an irreducible σ-discrete lift `R` of `π₀`.
3. The orbit decomposition writes `R` as the product of the `t` σ-conjugates of a
   square-integrable block `Q` of exact period `t`.
4. The orbit identification, applied to `π₀`, `R` and this decomposition, shows that `Q` is
   supercuspidal and that `t` equals the order of the stabilizer of `π₀`, hence `t = s`.
   It works on p-adic realizations of the two fields. Evaluating the denominators of the
   self-pair identity at the residue cardinality of `E` excludes a block that is not
   supercuspidal. Comparing orders at one identifies the period with the stabilizer order.
5. The pullback along the norm of the same determinant twist carries `Π` to a σ-lift of
   `π₀`. Uniqueness identifies this twisted lift with `R`.
6. Twisting back by the inverse norm character transports the orbit product to `Π`. The
   block becomes `(χ ∘ det) ⊗ Q` for that inverse character `χ`. The twist preserves
   irreducibility and supercuspidality. It also preserves the period, because `χ` is
   σ-invariant.

In higher rank `s ∣ l` holds because the stabilizer is a subgroup of `K(E/F)`, which has
order `l` (`normTwistStabilizer_card_dvd`).

## Universes

The target is used at four independent universes `u, v, uV, uW`. The two lift spaces
compared by uniqueness both live in `uW`, so uniqueness is used at `.{u, v, uV, uW, uW}`.
The orbit decomposition involves only the two fields and the upper space, so it is used
at `.{u, v, uW}`.

## Noncircularity

The noncircularity check is declaration-level. Starting from `cuspidalSigmaLiftStructure`,
it follows the constants used in the type and value of every declaration reached. These
transitive dependencies (438,264 constants) contain none of
`Langlands.Henniart.LocalCyclicBaseChangeStatement`,
`Langlands.BaseChange.CuspidalSigmaLiftExistenceStatement` and
`Langlands.BaseChange.CuspidalSigmaLiftConductorStatement`. The same check for each of the
four inputs above reaches neither those three propositions nor
`CuspidalSigmaLiftStructureStatement`. The theorem depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`.

The module import graph is larger than these dependencies. Through
`Langlands.BaseChange.CuspidalSigmaLiftStructureFromSelfPair` this module transitively
imports `Langlands.BaseChange.CuspidalSigmaLiftExistenceStatement`. Through
`Langlands.BaseChange.SigmaLiftSelfPairLFactor` it transitively imports
`Langlands.BaseChange.CuspidalSigmaLiftConductorStatement`. Those imports bring the two
propositions into scope, but no declaration used by the proof refers to them.

## Sources

- Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en
  caractéristique non nulle*, Mém. SMF 124 (2011), II.4.12, Proposition (printed p. 96,
  PDF p. 104), with II.1.3 (printed p. 56) for `K(E/F)` and II.4.6–II.4.7 (printed
  pp. 88–89) for the passage through essentially square-integrable representations and
  determinant twists. Literature ID
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, SHA-256
  `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`. Henniart–Lemaire
  also treat positive characteristic. The Library statement and this proof are restricted
  to characteristic zero.
- Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula* (1989), Chapter 1, Lemma 6.10 (printed p. 62), the case of prime degree.
  Literature ID `arthur-clozel-1989-base-change`.

The Lean proof follows Henniart–Lemaire for arbitrary cyclic degree. In place of the
Jacquet-module argument of Arthur–Clozel, it uses the Rankin–Selberg self-pair
comparison to rule out a block that is not supercuspidal.
