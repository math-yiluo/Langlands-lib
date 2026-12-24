# Conjugacy of Weil-stable pinnings

The module `Langlands.Endoscopy.Cover.PinnedDualGroupSplittingConjugacy` proves
`Langlands.Endoscopy.Cover.PinnedDualGroup.SplittingConjugacyStatement` as the theorem
`PinnedDualGroup.splittingConjugacy`. Let `D` and `D'` be pinned dual groups in the same matrix
L-group `L`, for bases `b` and `b'` of the split pairing `P`. Let `s` be a pinned Weil section
of both, and suppose the torus embeddings of `D` and `D'` are conjugate under `L.dual` up to an
element of the Weyl group. Then there are `g ∈ L.dual` commuting with every `s w`, a Weyl element
`ω` and a pinned isomorphism `φ` from the pinning of `D'` to that of `D` with
`IsTransport D D' g ω φ`. So the two pinnings are conjugate under the centralizer of the
section.

This is the argument of Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann.
278 (1987), §2.6.1, and it rests on Kottwitz, *Stable trace formula: cuspidal tempered terms*,
Duke Math. J. 51 (1984), Lemma 1.6 (p. 615).

## Declarations

- `PinnedDualGroup.IsTransport.exists_commute`: given `IsTransport D D' g ω φ` and a common pinned
  Weil section `s`, there is `g' ∈ L.dual` commuting with every `s w` and with
  `IsTransport D D' g' ω φ`, for the same `ω` and `φ`.
- `PinnedDualGroup.splittingConjugacy`: the statement `SplittingConjugacyStatement`.

## Proof of `IsTransport.exists_commute`

For each `w`, `IsPinnedWeilSection.pinned` supplies a pinned automorphism `θ_w` of the pinning of
`D` with `D.matrix (θ_w h) = s w · D.matrix h · (s w)⁻¹`. Let `A` be the set of the `θ_w`.
Write `g = D.matrix y` for a complex point `y` of `D.group` (`D.dual_eq`). Then
`D.matrix (y⁻¹ θ_w(y)) = g⁻¹ s_w g s_w⁻¹`. This matrix commutes with every matrix of `L.dual` by
`PinnedDualGroup.IsTransport.commute_commutator`, so `y⁻¹ θ_w(y)` is central in the complex
points of `D.group` (`D.matrix_injective`).

Over `ℂ`, `SplitPinning.exists_fixed_mul_torusPoint_mul` writes `y = x · t · u` with `t` a point of
the pinned torus, `x` and `u` fixed by every `θ ∈ A`, and `t⁻¹ θ(t)` central. By
`SplitPinning.characterValues_root_indexEquiv_eq_of_commute`, each simple root takes the same
value on `t` at `θ.indexEquiv a` as at `a`. `SplitPinning.exists_fixed_torusPoint_of_simple` then
gives a torus point `t₁` fixed by every `θ ∈ A` with the same simple-root values as `t`. The
quotient `c = t₁⁻¹ t` is killed by the simple roots, so its image in `D.group` is central
(`SplitPinning.commute_of_simpleRoot_characterValues_eq_one`). The simple-root values are
compared through `characterValues_apply`, where the character evaluation is multiplicative.

Put `y' = x · t₁ · u`. Since `c` is central, `y = y' · c`. Each `θ ∈ A` fixes `x`, `u` and `t₁`
(through `SplitPinning.Iso.map_inclusion`), hence `y'`. Let `g' = D.matrix y'`. Then
`s_w g' s_w⁻¹ = D.matrix (θ_w y') = g'`. The transport identity
`D'.matrix h = g · D.matrix (φ h) · g⁻¹` becomes `D'.matrix h = g' · D.matrix (φ h) · g'⁻¹`,
because `D.matrix c` commutes with `D.matrix (φ h)`. The datum condition of `IsTransport` does not
involve the conjugating matrix.

## Proof of `splittingConjugacy`

`PinnedDualGroup.exists_isTransport` turns the conjugacy of the torus embeddings into a transport
`IsTransport D D' g ω φ`. `IsTransport.exists_commute` then replaces `g` by a matrix commuting
with the section.
