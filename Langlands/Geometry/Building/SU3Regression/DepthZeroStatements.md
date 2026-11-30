# The quasi-split `SU_3`: chamber quotients and reductivity at vertices

Module `Langlands.Geometry.Building.SU3Regression.DepthZeroStatements`, namespace
`Langlands.Geometry.Building`.

This module states three propositions about KP building data of the quasi-split `SU_3` and
does not prove them. Together they are the parts of `SU3DepthZeroQuotientsStatement`
(module `Langlands.Geometry.Building.SU3Regression.RootsAndBuilding`) that are not orders of
finite reductive quotients at vertices: the orders at chambers and the reductivity or
non-reductivity of the neutral special fibre at vertices.

| statement | clauses of `SU3DepthZeroQuotientsStatement` |
| --- | --- |
| `SU3ChamberQuotientOrderStatement` | the two chamber clauses (unramified and ramified), verbatim |
| `SU3VertexNonReductiveStatement` | the `¬ IsConnectedReductive` halves of the vertex clauses outside the orbit of `x₀` (unramified) and at every vertex (ramified) |
| `SU3HyperspecialReductiveStatement` | the `IsConnectedReductive` half of the vertex clause for the orbit of `x₀` (unramified) |

## Common quantifiers

All three statements quantify, exactly as `SU3DepthZeroQuotientsStatement` does, over

- a nonarchimedean local field `F` in universe `u`, with residue field `𝓀[F]` and
  `q = Nat.card 𝓀[F]`;
- a field `E : Type u` with `Algebra F E`, `Algebra.IsQuadraticExtension F E` and
  `Algebra.IsSeparable F E`;
- a diagonal Hermitian form `H : HermitianRoot.DiagonalForm (SU3Root.fieldInvolution F E) Unit`
  and a unit weight `w : Unit → Eˣ` with `hw : ∀ i, (w i : E) = H.weight i`;
- a KP building datum `D` of `G = HermitianRoot.SchemeModel.groupScheme F E H w hw` with the
  premise `D.SatisfiesGroupAxioms`.

The two cases of `E/F` are `IsUnramifiedLocalQuadratic F E` and `IsRamifiedLocalQuadratic F E`,
and an unramified base point is an `x₀ : D.base.Apartment` with
`D.base.IsUnramifiedSU3BasePoint x₀`; all three are defined in `RootsAndBuilding`. For a
building facet `x`, `(D.models.facetModels.model x).neutral.specialFibre` is the special fibre
`𝒢_x ⊗ 𝓀[F]` of the neutral model, and `D.reductiveQuotientPoints x` is the group `Ḡ_x(𝓀)` of
residue-field points of the specified reductive quotient. The facet of a vertex `y` is any
building facet `x` with `y ∈ x.val`.

## The statements

### `SU3ChamberQuotientOrderStatement` (KP §3.2(a), (c); Axiom 4.1.22)

For every chamber `C` (`D.base.IsChamber C.val`):

- if `E/F` is unramified, `Nat.card (D.reductiveQuotientPoints C) = q ^ 2 - 1`;
- if `E/F` is ramified, `Nat.card (D.reductiveQuotientPoints C) = q - 1`.

The subtractions are in `ℕ`; `q ≥ 2` makes them exact. Each equation also asserts that the group
is finite.

*Origin.* At a chamber, `Ḡ_C` is a torus (Remark 4.1.23; in the Library
`facetQuotient_isTorus_iff_isChamber`). For Kaletha–Prasad's models it is the torus
`𝒯 = R_{𝔣_E/𝔣} 𝔾_m` of §3.2(a) and (c), with `𝒯(𝔣) = T(F)_0/T(F)_{0+} = 𝔣_E^×`, where
`T = Z_G(S) ≅ R_{E/F} 𝔾_m`. So `#Ḡ_C(𝓀) = #𝔣_E − 1`, which is `q² − 1` if `E/F` is unramified
and `q − 1` if it is ramified (`𝔣_E = 𝔣`).

For an arbitrary datum `D` the same numbers arise as follows, with `p` the residue
characteristic. The reduction `P_C → Ḡ_C(𝓀)` is surjective with kernel the positive subgroup
`P_{C,0+}`, which is pro-`p`. For a chamber `C` of the standard apartment the parahoric is
`P_C = P_{C,0+} · T(F)^0`, where `T(F)^0` is the subgroup of KP Definition 2.6.23(2)
(`ParahoricBuildingData.centralizerZero` in the Library); for `T ≅ R_{E/F} 𝔾_m` it is the
maximal bounded subgroup `𝓞_E^× = T(F)_0` of §3.2(a). Hence
`#Ḡ_C(𝓀) = [T(F)^0 : T(F)^0 ∩ P_{C,0+}]`. The group `Ḡ_C(𝓀)` is the group of points of a torus
over a finite field and has order prime to `p`, while `T(F)^0 ∩ P_{C,0+}` is pro-`p`. So
`T(F)^0 ∩ P_{C,0+}` is the largest pro-`p` subgroup `1 + 𝔭_E` of `𝓞_E^×`, and
`#Ḡ_C(𝓀) = [𝓞_E^× : 1 + 𝔭_E] = #𝔣_E − 1`. Chambers outside the standard apartment are
`G(F)`-conjugate to chambers in it.

### `SU3VertexNonReductiveStatement` (KP Corollary 3.2.6; Theorem 9.9.3(1))

For every vertex `y` (`D.base.IsVertex y`) with facet `x`:

- if `E/F` is unramified, `x₀` is an unramified base point, and `y` is not in the `G(F)`-orbit
  `MulAction.orbit (rationalPoints G) (D.base.apartmentMap x₀)`, then
  `¬ IsConnectedReductive (𝒢_x ⊗ 𝓀[F])`;
- if `E/F` is ramified, then `¬ IsConnectedReductive (𝒢_x ⊗ 𝓀[F])`.

### `SU3HyperspecialReductiveStatement` (KP §3.2(f); Theorem 9.9.3(1))

If `E/F` is unramified, `x₀` is an unramified base point, and the vertex `y` with facet `x` lies
in the `G(F)`-orbit of `D.base.apartmentMap x₀`, then `IsConnectedReductive (𝒢_x ⊗ 𝓀[F])`.

*Origin of the two reductivity statements.* This is the paragraph *Reductivity* of
`RootsAndBuilding.md`, recalled briefly. The neutral special fibre `𝒢_x ⊗ 𝓀` is smooth and
connected of dimension `dim G = 8`. It is connected reductive exactly when its unipotent
radical, which is smooth and connected, is trivial, that is, when `dim Ḡ_x = 8`. The big cell
`Ū⁻ × Z̄ × Ū` of the rank-one group `Ḡ_x` gives `dim Ḡ_x = dim Z̄ + 2 · dim Ū`, where `Z̄` is
the centralizer of the image of the split torus and `Ū` the root group of the positive elements
of `Φ_x`. With the affine roots of Corollary 3.2.6:

- unramified `E/F`, vertices of the orbit of `x₀` (`Φ_x = {±a, ±2a}`): `dim Ū = 3`,
  `dim Z̄ = 2` and `dim Ḡ_x = 8`, so `𝒢_x ⊗ 𝓀` is reductive, the quasi-split `SU_3` of
  `𝔣_E/𝔣`;
- unramified `E/F`, other vertices (`Φ_x = {±2a}`): `dim Ḡ_x ≤ 2 + 2 = 4 < 8`;
- ramified `E/F` (`Φ_x = {±a}` or `{±2a}`): `dim Ḡ_x ≤ 2 + 2 = 4 < 8`.

The paragraph *Every datum* of `RootsAndBuilding.md` explains why these dimensions hold for every
datum with `D.SatisfiesGroupAxioms`: `dim Ū` is read off from the number `q^{dim Ū} + 1` of
chambers at the vertex (`SU3ReducedBuildingStatement`, Axiom 4.1.22(5)), and `dim Z̄ ≤ 2` because
`Z̄` is the image of the special fibre of the centralizer of the integral split torus, whose
generic fibre is `T`. At a vertex of the orbit of `x₀`, `dim Z̄ = 2` follows from
`#Z̄(𝓀) = q² − 1 ≠ q − 1`.

This agrees with Kaletha–Prasad, Theorem 9.9.3(1): the parahoric model at `x` is reductive if
and only if `x` is hyperspecial. For unramified `E/F` the hyperspecial vertices are those of the
orbit of `x₀` (§3.2(f)); for ramified `E/F` there are none.

## Sources

- Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
  `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732` (PDF page = printed page
  + 31):
  - Definition 2.6.23(2), the subgroup `Z(F)^0` of the minimal Levi subgroup (printed p. 104,
    PDF 135);
  - §3.2(a), the filtration of `T(F)` and `T(F)_0/T(F)_{0+} = 𝔣_E^× = 𝒯(𝔣)` (printed
    pp. 147–148, PDF 178–179); Lemma 3.2.5 (printed pp. 150–151, PDF 181–182); §3.2(c), the
    standard apartment, the groups `G_v`, `P_v/P_v^+ = 𝒯(𝔣)` at non-special points, and the affine
    roots with Corollary 3.2.6 (printed pp. 152–153, PDF 183–184); §3.2(f), the tree and its
    hyperspecial vertices (printed p. 156, PDF 187);
  - Axiom 4.1.22 and Remark 4.1.23 (printed pp. 163–165, PDF 194–196);
  - Theorem 9.9.3(1) and the recollection of hyperspecial vertices before it (printed p. 380,
    PDF 411).
