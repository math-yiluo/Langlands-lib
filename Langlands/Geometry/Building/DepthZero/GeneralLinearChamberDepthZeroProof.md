# Proof: depth zero at the chambers of `GL_N`

Module `Langlands.Geometry.Building.DepthZero.GeneralLinearChamberDepthZeroProof`.

The theorem `Langlands.Geometry.Building.generalLinearChamberDepthZero` proves
`Langlands.Geometry.Building.GeneralLinearChamberDepthZeroStatement` at every universe `u`: for
a nonarchimedean local field `F` with residue field `𝓀[F]` of `q` elements, every `N`, every
`D : KPBuildingDatum` of `GL_N` over `F` with `D.SatisfiesGroupAxioms`, with
`I = generalLinearIwahoriPoints F N` the standard Iwahori subgroup, and every chamber `C` of the
reduced building,

- the finite reductive quotient at `C` has `(q - 1) ^ N` elements;
- for every `g ∈ G(F)` with `D.parahoric C = g I g⁻¹`, the radical preimage `P_{C,0+}` is
  normal in `P_C = D.parahoric C`, and `P_C / P_{C,0+} ≃* (𝓀[F]ˣ)^N`, the `i`-th coordinate of
  the class of `p` being the residue of the `i`-th diagonal entry of `g⁻¹ p g`;
- for `N ≥ 2` the special fibre of the neutral model at `C` is not connected reductive.

It adds no premise.

## Proof

The theorem introduces the data of the statement and combines one component result for each
conjunct, all from the module
`Langlands.Geometry.Building.DepthZero.GeneralLinear.DepthZeroQuotient` (namespace
`Langlands.Geometry.Building.GeneralLinearDepthZero`).

1. **Order.** `chamber_card_finiteReductiveQuotientGroup`. A conjugating `g` exists by
   `generalLinearChamberParahoric`; the reductive quotient's points are in bijection with
   `P_C / P_{C,0+}` (`card_finiteReductiveQuotientGroup`), which is `(𝓀[F]ˣ)^N` by step 2, the
   rational points of the diagonal torus over `𝓀[F]`, of order `(q - 1) ^ N`
   (`card_diagTorus_rationalPoints`).
2. **The quotient.** `chamber_quotientEquiv`. The map `P_C → (𝓀[F]ˣ)^N` taking the residues of
   the diagonal entries of `g⁻¹ p g` is surjective with open kernel `g I⁺ g⁻¹ ∩ P_C`, `I⁺` the
   pro-unipotent radical of `I`. By the one-group axioms `P_{C,0+}` is pro-`p`, so its image is
   a normal `p`-subgroup of `(𝓀[F]ˣ)^N`, hence trivial (`eq_bot_of_isPGroup_units_pi`, module
   `Langlands.GroupTheory.ProPKernelComparison`): `P_{C,0+} ⊆ g I⁺ g⁻¹`. At a chamber
   `P_{C,0+}` is a maximal open pro-`p` subgroup of `G(F)^0`
   (`BruhatTits.MaximalProP.facetPositive_maximal_iff_isChamber`), and `g I⁺ g⁻¹` is an open
   pro-`p` subgroup of `P_C`, so the two are equal and the map induces the isomorphism.
3. **Non-reductivity.** `chamber_not_isConnectedReductive`. If the special fibre at `C` were
   connected reductive, its unipotent radical would be trivial and `P_{C,0+}` would consist of
   the integral sections reducing to `1`; these map into `P_{Fa,0+}` for every face `Fa ≼ C`
   under the model morphisms (`positivePoints_le_of_isConnectedReductive`). The compact
   subgroup `g K g⁻¹ ⊇ g I g⁻¹`, `K = GL_N(𝒪[F])`, is a vertex parahoric
   (`generalLinearVertexParahoric`) and hence the parahoric of a face `Fa ≼ C`
   (`BruhatTits.MaximalProP.exists_facetZeroFixer_eq_of_isCompact`), with
   `P_{Fa,0+} = g K⁺ g⁻¹`. Reductivity would give `I⁺ ⊆ K⁺`, contradicting
   `[I⁺ : K⁺] = q ^ (N choose 2) > 1` for `N ≥ 2`
   (`positivePoints_relIndex_generalLinearIwahoriPositivePoints`).

The argument for step 3 uses rational points and the model morphisms only; it does not compare
dimensions.

## Source

Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New Approach*, Cambridge University
Press, 2023 (PDF page = printed page + 31): Proposition 8.4.14 (printed p. 306, PDF p. 337),
§13.2.6 (printed p. 470, PDF p. 501), Definition 7.4.5 (printed p. 256, PDF p. 287) and
15.1.33 (printed p. 524, PDF p. 555). Literature ID
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`. The Lean proof follows the
route described above.
