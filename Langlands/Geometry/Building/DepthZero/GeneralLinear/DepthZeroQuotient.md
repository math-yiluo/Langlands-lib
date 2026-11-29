# Depth-zero quotients of conjugates of `GL_N(𝒪[F])` and of the Iwahori subgroup

Module `Langlands.Geometry.Building.DepthZero.GeneralLinear.DepthZeroQuotient`
(namespace `Langlands.Geometry.Building.GeneralLinearDepthZero`).

Let `F` be a nonarchimedean local field with residue field `𝓀[F]` of characteristic `p` and
`q` elements, `G = GL_N` over `F`, and `D : KPBuildingDatum G` building data satisfying the
one-group axioms (`D.SatisfiesGroupAxioms`). Write `K = GL_N(𝒪[F])` (the integral points of the
standard model), `K⁺` for the kernel of reduction `K → GL_N(𝓀[F])`, `I` for the standard
Iwahori subgroup `generalLinearIwahoriPoints F N` and `I⁺` for its pro-unipotent radical
`generalLinearIwahoriPositivePoints F N`. For a facet `x`, `P_x = D.parahoric x` and
`P_{x,0+}` is the radical preimage (the positive points of the facet's reductive quotient
datum, `D.parahoricRadical x` as a subgroup of `P_x`). This module computes `P_x / P_{x,0+}`
when `P_x` is a conjugate of `K` and when `x` is a chamber with `P_x` a conjugate of `I`, and
shows that for `N ≥ 2` the special fibre at a chamber is not connected reductive
(Kaletha–Prasad, *Bruhat–Tits theory: a new approach*, Proposition 8.4.14, §13.2.6, 15.1.33).

## Contents

- Conjugation API: `mem_map_conj_iff` (`y ∈ g H g⁻¹ ↔ g⁻¹ y g ∈ H`), `conjEquiv`
  (`P ≃* K` for `P = g K g⁻¹`, by `p ↦ g⁻¹ p g`), `isOpen_map_conj`.
- `generalLinear_normal_pGroup_eq_bot`: `GL_N(k)` over a finite field `k` has no nontrivial
  normal `p`-subgroup; this is `IsConnectedReductive.normal_pGroup_eq_bot` for `GL_N`.
- `card_finiteReductiveQuotientGroup`: for any `D` satisfying the one-group axioms,
  `|Ḡ_x(𝓀[F])| = |P_x / P_{x,0+}|`.
- `conjResidue` (with `_apply`, `_surjective`, `_ker`) and `map_conj_positivePoints_le`: for
  `H ≤ GL_N(𝓀[F])` and `P = g K_H g⁻¹`, `K_H` the preimage of `H` in `K`, the map
  `p ↦ (g⁻¹ p g mod ϖ) ∈ H`; it is surjective with kernel `g K⁺ g⁻¹ ∩ P`.
- `exists_vertexReduction`: if `P_x = g K g⁻¹` for a facet `x`, the map
  `r : P_x → GL_N(𝓀[F])`, `p ↦ (g⁻¹ p g mod ϖ)`, is surjective, and its kernel is both
  `g K⁺ g⁻¹ ∩ P_x` and the radical preimage `P_{x,0+}`.
- `positivePoints_eq_map_conj_of_parahoric_eq`: if `P_x = g K g⁻¹`, then
  `P_{x,0+} = g K⁺ g⁻¹`.
- `vertex_quotientEquiv`: if `P_x = g K g⁻¹`, then `P_{x,0+}` is normal in `P_x` and
  `P_x / P_{x,0+} ≃* GL_N(𝓀[F])`, sending the class of `p` to the reduction of the integral
  matrix `g⁻¹ p g`.
- `vertex_card_finiteReductiveQuotientGroup`: at a vertex facet,
  `|Ḡ_x(𝓀[F])| = ∏_{i < N} (q^N - q^i)`.
- `conjDiagonal` (with `_apply`, `_surjective`, `_ker`): for `P = g I g⁻¹`, the map
  `P → (𝓀[F]ˣ)^N` sending `p` to the residues of the diagonal entries of `g⁻¹ p g`, computed
  as the depth-zero reduction of the Iwahori model onto the diagonal torus; it is surjective
  with kernel `g I⁺ g⁻¹ ∩ P`.
- `isOpen_isProP_map_conj_iwahoriPositive`: `g I⁺ g⁻¹` is an open pro-`p` subgroup of `G(F)`.
- `positivePoints_eq_map_conj_of_parahoric_eq_iwahori`: if `C` is a chamber and
  `P_C = g I g⁻¹`, then `P_{C,0+} = g I⁺ g⁻¹`.
- `exists_chamberReduction`, `chamber_quotientEquiv`: if `C` is a chamber and
  `P_C = g I g⁻¹`, then `P_{C,0+}` is normal in `P_C` and `P_C / P_{C,0+} ≃* (𝓀[F]ˣ)^N`, the
  `i`-th coordinate of the class of `p` being the residue of the `i`-th diagonal entry of
  `g⁻¹ p g`.
- `chamber_card_finiteReductiveQuotientGroup`: at a chamber, `|Ḡ_C(𝓀[F])| = (q - 1)^N`.
- `positivePoints_le_of_isConnectedReductive`: for facets `Fa ≼ C`, if the special fibre of the
  neutral model at `C` is connected reductive, then `P_{C,0+} ⊆ P_{Fa,0+}`.
- `chamber_not_isConnectedReductive`: for `N ≥ 2` and a chamber `C`, the special fibre of the
  neutral model at `C` is not connected reductive.

## Proofs

**Vertex.** The one-group axioms make the reduction `P_x → Ḡ_x(𝓀[F])` of the facet's reductive
quotient datum surjective, with kernel `P_{x,0+}`, an open pro-`p` subgroup, and `Ḡ_x` connected
reductive. The map `r` is surjective with kernel `g K⁺ g⁻¹ ∩ P_x`, also open and pro-`p`
(`localField_isProP_positivePoints` for the standard model, transported by conjugation). Both
targets `Ḡ_x(𝓀[F])` and `GL_N(𝓀[F])` have no nontrivial normal `p`-subgroups
(`IsConnectedReductive.normal_pGroup_eq_bot`), so the two kernels coincide
(`IsProPSubgroup.ker_eq_ker`). No comparison of the two integral models is needed. The
isomorphism is then `P_x / ker r ≃ GL_N(𝓀[F])`, and the count is `Matrix.card_GL_field`.

**Chamber.** By the one-group axioms `P_{C,0+}` is pro-`p`, so its image under the surjection
`conjDiagonal` (with open kernel) is a normal `p`-subgroup of `(𝓀[F]ˣ)^N`, hence trivial
(`eq_bot_of_isPGroup_units_pi`): `P_{C,0+} ⊆ g I⁺ g⁻¹`. For a chamber, `P_{C,0+}` is a maximal
open pro-`p` subgroup of the zero subgroup `G(F)^0 = D.base.zeroSubgroup`
(`BruhatTits.MaximalProP.facetPositive_maximal_iff_isChamber`), and `g I⁺ g⁻¹` is an open
pro-`p` subgroup of `P_C ⊆ G(F)^0` (`parahoric_eq_pointwiseFixer_inf`), so the inclusion is an
equality. The kernel of
`conjDiagonal` is thus `P_{C,0+}`, which gives the isomorphism; the count is the number of
rational points of the diagonal torus (`card_diagTorus_rationalPoints`).

**Non-reductivity at a chamber.** If the special fibre `𝒢_C ⊗ 𝓀[F]` is connected reductive,
its unipotent radical over `𝓀[F]` is trivial (`IsConnectedReductive.hasTrivialUnipotentRadical`),
so the radical points of `C` are trivial (`IsUnipotentRadical.range_eq_bot`) and `P_{C,0+}`
consists of the images of the integral sections reducing to `1`. For a face `Fa ≼ C` the model
morphism `𝒢_C → 𝒢_Fa` is the identity on generic points and commutes with reduction
(`neutral_integralPointMap`, `neutral_reduction_naturality`), so such a section is carried to a
section reducing to `1` at `Fa`; this gives `positivePoints_le_of_isConnectedReductive`.

For `chamber_not_isConnectedReductive`, write `P_C = g I g⁻¹`
(`generalLinearChamberParahoric`) and choose a vertex facet `x'` with `P_{x'} = g K g⁻¹`
(`generalLinearVertexParahoric`). This is a compact subgroup of `G(F)^0` containing `P_C`
(`isCompact_integralPoints_localField`, `generalLinearIwahoriPoints_le_integralPoints`), hence
the parahoric of a face `Fa ≼ C`
(`BruhatTits.MaximalProP.exists_facetZeroFixer_eq_of_isCompact`). Then
`P_{Fa,0+} = g K⁺ g⁻¹` and `P_{C,0+} = g I⁺ g⁻¹`, and reductivity at `C` would give
`I⁺ ⊆ K⁺`. This contradicts `[I⁺ : K⁺] = q ^ (N choose 2) > 1`
(`positivePoints_relIndex_generalLinearIwahoriPositivePoints`), as `q ≥ 2` and `N ≥ 2`.
The argument uses only rational points and the model morphisms; it does not compare dimensions.
