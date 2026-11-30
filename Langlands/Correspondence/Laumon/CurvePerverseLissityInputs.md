# Inputs of Laumon's lissity criterion for perverse sheaves on a curve

Module `Langlands.Correspondence.Laumon.CurvePerverseLissityInputs`, namespace
`Langlands.Henniart.Laumon`. It imports `Langlands.Correspondence.Laumon.EulerPoincare` and
states two propositions about the cohomology sheaves of a bounded constructible `ℓ`-adic complex
`K` on a scheme over a finite field, and their conjunction. Laumon's proof of Lemme (2.2.1.1)
(Laumon 1987, p. 155) rests on them. The file states the propositions and does not prove them.
The module `Langlands.Correspondence.Laumon.CurvePerverseLissityReduction` proves that, together
with `LocalTermsStatement`, they imply `CurvePerverseLissityStatement`.

## Notation

`k` is a finite field, `ℓ` a prime different from the characteristic of `k`, and `X` a `k`-scheme
(an object of `Over (Spec k)`). `K` is an object of `Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧`.
The closed points of `X` are the points of `X.left.finitePoints`, those with finite residue field.
As in the module `EulerPoincare`:

- `curveCohomologySheaf ℓ X.left K i` is the `i`-th cohomology sheaf `𝓗ⁱK`, a sheaf of modules on
  the pro-étale site of `X`;
- `stalkDimension k ℓ X K i z` is the dimension of the stalk at the closed point `z` of the `i`-th
  cohomology sheaf of the Weil realization `weilRealization k ℓ X K` of `K` on `X_k̄`
  (weil-conjectures' `WeilComplex.homologySheaf` and `WeilSheaf.stalk`): the stalk of `𝓗ⁱK` at a
  geometric point above `z`;
- `genericStalk ℓ X.left (𝓗ⁱK)` is the stalk of `𝓗ⁱK` at the generic geometric point, and its
  dimension is the generic rank of `𝓗ⁱK`.

A Weil sheaf `G` has finite support when `WeilSheaf.support G`, the set of closed points at which
the stalk of `G` is nonzero, is finite.

## Statements

| Declaration | Statement |
|---|---|
| `ClosedStalkVanishingStatement` | for `X` separated, quasi-compact and locally of finite type over `k`, an integer `i` and an open `U` of `X`: if `stalkDimension k ℓ X K i z = 0` at every closed point `z ∈ U`, then the restriction `(U.ι)^* 𝓗ⁱK` is zero |
| `PunctualFreeSpecializationStatement` | for `X` moreover smooth of relative dimension one and integral, and an integer `i` such that the cohomology sheaf `𝓗ⁱ` of the Weil realization of `K` has no nonzero subsheaf of finite support: at every closed point `z`, `stalkDimension k ℓ X K i z ≤ dim genericStalk(𝓗ⁱK)`, and if the two are equal, then `𝓗ⁱK` is lisse on an open neighbourhood `U` of `z`, that is `(U.ι)^* 𝓗ⁱK` is lisse |
| `CurvePerverseLissityInputStatement` | `ClosedStalkVanishingStatement ∧ PunctualFreeSpecializationStatement` |

The hypothesis of `PunctualFreeSpecializationStatement` is the second half of weil-conjectures'
`WeilComplex.IsCurvePerverseLower` for `i = -1`: every monomorphism `G ⟶ 𝓗ⁱ` of Weil sheaves
whose source has finite support has zero source.

## Mathematical content and sources

Laumon proves Lemme (2.2.1.1) (p. 155) in one line: for a perverse sheaf `K` on a smooth curve,
`𝓗⁰(K)` has punctual support, `𝓗⁻¹(K)` has no sections with punctual support, and the other
`𝓗ⁱ(K)` vanish ([B-B-D] (4.0), as cited by Laumon). The two statements here are the facts about
`ℓ`-adic sheaves on a curve that turn this description into the inequalities and equivalences
of the lemma.

- `ClosedStalkVanishingStatement`. The support of a constructible sheaf is a constructible set,
  and on a scheme of finite type over a field every nonempty constructible set contains a closed
  point. So a constructible sheaf whose stalks vanish at all closed points of an open `U` vanishes
  on `U`. It is stated for the geometric stalks of the Weil realization, in which `stalkDimension`
  is defined. In the reduction it shows that `𝓗⁰K`, of finite support, vanishes on an open
  neighbourhood of every closed point where its stalk vanishes, and that the cohomology sheaves
  outside degrees `-1` and `0` vanish on every open.
- `PunctualFreeSpecializationStatement`. Let `F = 𝓗ⁱK` be lisse on a dense open `j : V → X`. If
  `F` has no nonzero section with punctual support, the adjunction `F → j_*j^*F` is injective, so
  the stalk `F_z̄` embeds in the invariants of the inertia group at `z` acting on the generic stalk
  `F_η̄`. Hence `dim F_z̄ ≤ dim F_η̄ = r(F)` (Laumon (2.2.1): the local monodromy of `F` at `z` has
  rank `r(F)`). If equality holds, the inertia acts trivially and `F_z̄ ≅ F_η̄`; then `F` is
  unramified at `z` and `F → j_*j^*F` is an isomorphism near `z`, so `F` is lisse on a
  neighbourhood of `z`. Laumon uses this for `F = 𝓗⁻¹(K)` in Lemme (2.2.1.1). It is stated with
  the hypothesis on the Weil realization because perversity (`WeilComplex.IsCurvePerverse`) is
  defined there. The largest subsheaf of `F` on `X_k̄` with punctual support is stable under
  Frobenius, hence a Weil subsheaf, so the hypothesis says that `F` has no nonzero section with
  punctual support.

## Dependencies

Besides the declarations of `EulerPoincare` named above, the statements use weil-conjectures'
`WeilSheaf`, `WeilSheaf.support`, `WeilComplex.homologySheaf`, `ProEtale.IsAdicLisseSheaf` and
the pullback `(U.ι)^*ᵃ[ℓ]` of sheaves of modules along the inclusion of an open.
