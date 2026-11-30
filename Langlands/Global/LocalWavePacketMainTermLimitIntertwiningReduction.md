# Lapid's integrated main-term limit from four properties of intertwining operators

Module `Langlands.Global.LocalWavePacketMainTermLimitIntertwiningReduction` states and proves
`Langlands.Global.WavePacketMainTermLimitIntertwiningReductionStatement`, the implication

`IntertwiningSquareIntegrableExpansionStatement → IntertwiningCocycleStatement.{0} →
IntertwiningImaginaryUnitarityStatement → StandardIntertwiningWallShiftStatement →
WavePacketMainTermLimitStatement`.

The theorem `Langlands.Global.wavePacketMainTermLimitIntertwiningReduction` proves this
implication. The module does not prove any of the four inputs. Its conclusion,
`WavePacketMainTermLimitStatement` (module `Langlands.Global.LocalWavePacketMainTermLimitStatement`),
is the limit of the integrated main terms of formula (2) in Lapid's §8: the integral (18) of the
main terms over the two spectral parameters tends to the right side of formula (4).

## The inputs

The four inputs are statements on the intertwining operators `M(w, λ)`. Each is defined in its
own module, whose Markdown page gives its data and sources.

- `IntertwiningSquareIntegrableExpansionStatement` (module
  `Langlands.Global.AdelicIntertwiningSquareIntegrableExpansionStatement`): for a
  square-integrable form `φ ∈ A^2_P` and a Weyl conjugation `(w, c)` from `P` to `Q`, there is a
  finite expansion `M(w, λ)φ = ∑_q c_q(λ) χ_q` with `χ_q ∈ A^2_Q`, valid for `Re λ` sufficiently
  regular, whose coefficients are meromorphic in linear coordinates on one domain that contains
  the imaginary axis. This is the Library's finite-expansion form of Lapid's working hypothesis
  and of the holomorphy of `M(w, λ)` on the imaginary axis (Lapid 2011, §2, p.312).
- `IntertwiningCocycleStatement.{0}` (module `Langlands.Global.AdelicIntertwiningCocycleStatement`):
  the functional equation `M(w'w, λ) = M(w', wλ) M(w, λ)` for the continued operators: finite
  meromorphic expansions of `M(w, λ)φ`, of `M(w', μ)` applied to its vectors and of `M(w'w, λ)φ`
  satisfy this relation on their common domain.
- `IntertwiningImaginaryUnitarityStatement` (module
  `Langlands.Global.AdelicIntertwiningImaginaryUnitarityStatement`): on the imaginary axis the
  continued `M(w, λ)` preserves the inner products of finite families of square-integrable
  forms, the coordinates of the target being those of the source transported by `w`.
- `StandardIntertwiningWallShiftStatement` (module
  `Langlands.Global.AdelicStandardIntertwiningWallShiftStatement`): if `s ∈ Ω(S, S₂)` fixes the
  hyperplane `⟨μ, α^∨⟩ = 0` of `𝔞_S^*` pointwise, for a simple root `α ∉ S`, then
  `M(s, μ + δ)φ = M(s, μ)φ` whenever `⟨δ, α^∨⟩ = 0` (the rank-one property; Arthur 1982, §1,
  formula (1.3), p.1293).

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
Math. Proc. 13 (2011), registered as `lapid-2011-asymptotic-inner-product-truncated-eisenstein`
(PDF page = printed page + 9), §8, p.328, following J. Arthur, *On a family of distributions
obtained from Eisenstein series II: Explicit formulas*, Amer. J. Math. 104 (1982), §§1–2,
registered as `arthur-1982-eisenstein-distributions-II`. Lapid groups the main terms into
`(G, M)`-families `d_Q(λ; Λ)`, applies his Lemma 8 (§7, pp.326–327) to the inner integral, and
identifies the limit with the right side of (4) "by adjointness and change of variable". That the
`d_Q` form a `(G, M)`-family rests on the functional equations of the intertwining operators,
their unitarity on the imaginary axis and the rank-one formula (Arthur 1982, pp.1293 and
1298–1299). Lapid uses these properties of `M(w, λ)` as known; the implication stated here makes
the four of them that the Library's proof uses explicit premises.

## The proof

The proof composes five results of the Library; it contains no further argument.

1. `wavePacketMainTermFamily_of_intertwining` proves `WavePacketMainTermFamilyStatement` (module
   `Langlands.Global.LocalWavePacketMainTermFamilyStatement`) from the four inputs. That
   proposition is, after its binders and hypotheses, a conjunction of two clauses.
   - The first clause, the relation of the inner products `(M(t, λ)φ(λ), M(t', λ')φ'(λ'))_S` on
     a common wall, is `WavePacketMainTermWallStatement`, stated with the same binders and
     hypotheses. The theorem `wavePacketMainTermWallReduction` (module
     `Langlands.Global.LocalWavePacketMainTermWallReduction`) derives it from the four inputs.
   - The second clause, the value at the origin
     `(φ(λ), M(t', wλ)φ'(wλ))_P = (M(w, λ)φ(λ), φ'(wλ))_{P'}`, is
     `WavePacketMainTermOriginStatement`. The theorem `wavePacketMainTermOriginReduction` (module
     `Langlands.Global.LocalWavePacketMainTermOriginReduction`) derives it from the first input,
     `IntertwiningSquareIntegrableExpansionStatement`, alone.

   The Lean proof introduces the binders and hypotheses of `WavePacketMainTermFamilyStatement`
   and gives the pair of the two theorems applied to them. The two component propositions carry
   the same Lean `let` for the inner products, so the pair has the required type by unfolding
   the definitions.
2. `standardChamberParametrization` (module `Langlands.Global.StandardChamberParametrizationProof`)
   proves `StandardChamberParametrizationStatement`, the parametrization of the chambers of
   `𝔞_P` by the Weyl sets `Ω(P, S)`, with no premise.
3. `wavePacketMainTermLimitReduction` (module
   `Langlands.Global.LocalWavePacketMainTermLimitReductionProof`) proves
   `StandardChamberParametrizationStatement → WavePacketMainTermFamilyStatement →
   WavePacketMainTermLimitStatement`: the reindexing of the main terms by chambers, the change of
   the spectral measure, the integrated form of Lemma 8 and the identification of the limit.

`wavePacketMainTermLimitIntertwiningReduction` applies the theorem of step 3 to the theorem of
step 2 and to the result of step 1.
