# Pole orders at `s = 0` of pair L-factors of unitary supercuspidal classes

Module `Langlands.Global.Factors.RelativeAutomorphicPoleOrder`.
The automorphic pole formula used for the certified pole comparisons of
`Langlands.Global.PoleComparison.RelativeCertifiedPoleComparisons`. It uses the
modules `Langlands.Global.Factors.RelativePairLFactorReduction` and
`Langlands.Global.Factors.RelativePairLFactorProduct`.

## Provenance

Jacquet, Piatetski-Shapiro and Shalika, *Rankin–Selberg convolutions*, Amer. J.
Math. 105 (1983), registered `jpss-1983-rankin-selberg`.

- Proposition (8.1)(i), printed p.443 (PDF p.78). Let `π` be an irreducible
  supercuspidal representation of `GL_r` and `σ` a representation of Whittaker type of
  `GL_t`. If `r > t`, then `L(s, π × σ) = 1`. This is the unequal-rank case.
- Proposition (8.1)(ii), printed p.443 (PDF p.78). If `r = t` and `σ` is irreducible,
  then `L(s, π × σ) = ∏ (1 - a q^{-s})^{-1}`, where `a` runs over the complex numbers
  `q^{-u}` satisfying a condition on `π` and `σ`. The printed condition is
  `π ⊗ α^{-u} ≃ σ`. This lacks a contragredient, and the correct condition is
  `π ⊗ α^{-u} ≃ σ̃`. Henniart states the result with the contragredient in
  *Une caractérisation de la correspondance de Langlands locale pour GL(n)*, Bull.
  Soc. Math. France 130 (2002), §3.3, printed p.598, registered
  `henniart-2002-characterization`. For supercuspidal `π`, `π'` he writes
  `L(s, π × π') = ∏ L(s, χ)`, where `χ` runs over the quasicharacters of `F^×` with
  `π ≃ χ π'^∨`. If `π` has the form `ν^α π'^∨` with `α` real, then the only pole of
  `L(s, π × π')` on the real axis is simple and lies at `s = -α`. In particular, for
  supercuspidal `π`, `σ` of the same rank, `L(s, π × σ)` has a pole at `s = 0` exactly
  when `π ≅ σ̃`, and that pole is simple. This corrected form is the one used here,
  through the Library's `supercuspidalEqualRankLFactor` and
  `lPolynomialPoleOrderAtZero_of_supercuspidalEqualRank`.
- Proposition (8.4), printed pp.451–452 (PDF pp.86–87). Let
  `π = Ind(GL_r, Q; π_1, …, π_m)` and `σ = Ind(GL_t, R; σ_1, …, σ_n)` be normalized
  parabolic inductions from square-integrable representations `π_i`, `σ_j`. Then
  `L(s, π × σ) = ∏_{i,j} L(s, π_i × σ_j)`, the product being over all pairs of blocks.

Henniart uses these results in the proof of Lemme 2.8: Henniart, *Une preuve simple
des conjectures de Langlands pour GL(n) sur un corps p-adique*, Invent. Math. 139
(2000), printed p.448 (PDF p.10), registered `henniart-2000-simple-proof`. There the
local components are parabolically induced from unitary supercuspidal
representations. By [JPSS, Prop. 8.1 et 8.4] the pairing `⟨π, π'⟩_A` is then the order
of the pole at `s = 0` of `L(π × π'^∨, s)`. All of these inputs are proved in the
Library (`supercuspidalEqualRankLFactor`, `supercuspidalUnequalRankLFactor`,
`temperedLFactor`). The rest is derived bookkeeping.

## Content (namespace `Langlands.VirtualRepresentation.PadicSupercuspidal`)

- `mk_eq_unitaryContragredientBasisEquiv_iff`: two unitary supercuspidal classes
  `[A]`, `[B]` of the same rank satisfy `[A] = [B]^∨` iff `A ≅ B̃`. This follows from
  `SupercuspidalClass.contragredient_isoClass_eq_isoClass_iff`.
- `IsUnitaryBasisPairLPolynomial.rootMultiplicity_one`: for a self-dual measure, the
  JPSS pair L-polynomial `P` of two unitary basis classes `a`, `b` has
  `rootMultiplicity 1 P = [a = b^∨]`. In equal ranks this is the Library's
  `lPolynomialPoleOrderAtZero_of_supercuspidalEqualRank` with
  `contragredientIndicator`. In unequal ranks `P = 1`
  (`supercuspidalUnequalRankLFactor`) and `a ≠ b^∨` because the ranks differ.
- `orderAtOneHom_unitaryPairLHom`: the order at `X = 1` of the bilinear virtual pair
  factor `unitaryPairLHom ψ ν x y` is `-⟨x, y^∨⟩`. Both sides are ℤ-bilinear, and they
  agree on basis classes by the previous lemma.
- `IsUnitaryPairLFactor.rootMultiplicity_one`: if `1/P` is the virtual pair factor of
  `x`, `y`, then `rootMultiplicity 1 P = ⟨x, y^∨⟩`.
- `exists_equiv_unitarizableSupercuspidalProduct` from `UnitarySupportInduction`: an irreducible
  representation with a unitary lattice support is equivalent to the whole normalized
  induction of its unitarizable supercuspidal blocks. The blocks are square-integrable
  and unitarizable (`unitarizableSupercuspidal_isSquareIntegrable`). The induction is
  then irreducible (`Classification.squareIntegrableBlockInduction`). An irreducible
  subquotient of an irreducible representation is isomorphic to it
  (`CuspidalSupport.NormalHecke.nonempty_iso_of_isSubquotient`). No local Langlands
  input and no Théorème 2.4 is used.
- `rootMultiplicity_one_of_isLanglandsPairLPolynomial`: take irreducible
  representations with unitary supports `x`, `y`, and their classification pair
  L-polynomial `P` for any nontrivial `ψ` and self-dual `ν`. Then
  `rootMultiplicity 1 P = ⟨x, y^∨⟩`. Both are tempered
  (`isTempered_of_equiv_unitarizableSupercuspidalProduct`), so `P` is the actual
  symmetric JPSS polynomial (`IsLanglandsPairLPolynomial.symmetric_of_tempered`).
  `isUnitaryPairLFactor_of_equiv_productInduced` (`RelativePairLFactorProduct`) then
  applies.
- `rootMultiplicity_one_of_isAutomorphicPairLPolynomial`: the same statement for
  classes of irreducible admissible objects (`isAutomorphicPairLPolynomial_iff`).
