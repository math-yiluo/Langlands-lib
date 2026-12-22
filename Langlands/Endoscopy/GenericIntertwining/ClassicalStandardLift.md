# Packet systems compatible with the standard lift

## Source

- J. Arthur, *The endoscopic classification of representations: orthogonal and
  symplectic groups*, AMS Colloquium Publications 61 (2013).
  - Theorem 1.5.1, p. 42 (PDF p. 58): the local packets `Π_ψ` of `G ∈ Ẽ_sim(N)` are
    constructed from `ψ` by endoscopic transfer from the twisted group `G̃(N)`, that is,
    from the representation of `GL(N, F)` attached to the standard lift of `ψ`.
  - §2.1, p. 55 (PDF p. 71): the `θ̃(N)`-stable Whittaker datum `(B(N), χ(N))` of
    `GL(N)`: `B(N)` the standard Borel subgroup and
    `χ(N)(x) = ψ_F(x_{1,2} + ⋯ + x_{N-1,N})` on its unipotent radical, for a fixed nontrivial
    additive character `ψ_F`.
  - §2.2, pp. 62–63 (PDF pp. 78–79): for a tempered self-dual representation `π` of
    `GL(N, F)` with `(B(N), χ(N))`-Whittaker functional `ω` and an intertwining operator
    `Ĩ` from `π` to `π ∘ θ̃(N)`, `ω ∘ Ĩ = cω` with `c ≠ 0`, and the canonical extension is
    `π̃(N)(θ̃(N)) = c⁻¹ Ĩ`: the unique intertwining operator that fixes `ω`.

## Definitions

- `standardLiftRep L x e`: for a local packet system
  `L : Classification.LocalSystem (localWeilGroup F)`, a key `x` of its ordinary table
  `L.table none` and a topological group isomorphism
  `e : GL_N(F) ≃ₜ* ((L.transfer none).gl x).glGroup.X` (`N = x.G.degree`), the representation
  of `GL_N(F)` obtained by composing the representation of the principal data at `x` with `e`.
- `IsTemperedStandardLiftAt F ψF cGL L x : Prop`, for a p-adic field `F`, an additive
  character `ψF : AddChar F ℂ`, a map `cGL : Correspondence.FullMap F` and `L`, `x` as above.
  Write `D = (L.transfer none).gl x` (`PacketTable.PrincipalData`). The predicate asserts that
  there is `e : GL_N(F) ≃ₜ* D.glGroup.X` with:
  1. `e (θ g) = D.twist (e g)` for all `g`, where `θ = Shimura.KottwitzDual.twist N F` is the
     pinned involution `g ↦ J' (g⁻¹)ᵀ J'⁻¹`, `J'` the antidiagonal matrix with entries
     `J'_{k, N-1-k} = (-1)^k`;
  2. there are a Whittaker functional `Ω` of `standardLiftRep L x e` for the upper unipotent
     subgroup `upperUnipotent N F` and the character `entrywiseCharacter ψF N`
     (`u ↦ ψF (∑ u_{i,i+1})`), and a `WhittakerTwist` `T` for the involution
     `glTwist 1 N` (the same `θ`), the representation `standardLiftRep L x e` and `Ω`, with
     `D.extension v = T.op v` for all `v`;
  3. there is a parameter `φ` of the Weil group of the index `x.G` with
     `RepresentsTemperedParameter x.G x.ψ φ` (module
     [ClassicalPacketOccurrence](ClassicalPacketOccurrence.md): the parameter of `x` is the
     class of a tempered Arthur parameter with restriction `φ`), and a parameter `φ₀` of
     `ClassicalReflection.Tower.base F` with
     `φ(w, y) = φ₀(baseWeilEquiv F (CoTempered.ground _ w), y)`, such that for `N > 0`
     `standardLiftRep L x e` is attached to `φ₀` by `cGL` through `baseWeilEquiv F`
     (`IsGLParameterOf`, module [ClassicalGLParameter](ClassicalGLParameter.md)).
- `TemperedStandardLiftBelow F ψF cGL L N : Prop`: `IsTemperedStandardLiftAt F ψF cGL L x`
  for every key `x` of `L.table none` with tempered parameter and `x.G.degree < N`.

## Notes

- The ordinary table `L.table none` contains the keys of the indices with
  `G.extension = none`: `Index.oddSO`, `Index.sp` and `Index.evenO`. Unitary groups, whose
  standard lift goes to `GL_N(E)`, are not covered.
- Item 2 is Arthur's normalization. A `WhittakerTwist` operator `T.op` intertwines the
  representation with its composite with `θ` and fixes the functional `Ω`. If the Whittaker
  functionals form a line and the Whittaker coefficient map is injective, as for an
  irreducible generic representation, `WhittakerTwist.unique_op` shows that this
  determines `T.op`. The condition `ℓ ∘ T.op = ℓ` does not change when `Ω` is scaled.
- Arthur chooses the Whittaker datum `θ̃(N)`-stable (§2.1). Stability of
  `(upperUnipotent N F, entrywiseCharacter ψF N)` under `θ` is the hypothesis under which the
  Library's `WhittakerNormalizationStatement` constructs the normalized operator. The
  predicate neither assumes nor proves it.
- The predicate pins the group, the involution, the representation and its extension in the
  principal data. It places no condition on the matching relation
  `PacketTable.PrincipalData.matching`, which the Library treats as abstract data: the
  Library has no p-adic twisted endoscopic transfer that it could be compared with. The
  character relations of `L` (`LocalSystem.Character`) are stated relative to this matching.
  So a statement that relies on them as the characterization of Arthur's packets must pin
  the matching separately, for instance through the localizations of a global comparison.
- For the ordinary indices, `CoTempered.ground` is the identity of `localWeilGroup F`. Item 3
  then states that `φ₀` is `φ` read through `baseWeilEquiv F`.
- The predicate puts no condition on `cGL` or `ψF`. A statement that uses it adds
  `Correspondence.IsFullCorrespondence F cGL` and the nontriviality of `ψF` as separate
  hypotheses.
