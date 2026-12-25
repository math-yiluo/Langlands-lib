# Proof of the nonvanishing of the packet sum

The module `Langlands.Endoscopy.CoTempered.PacketNonvanishingProof` proves
`PacketNonvanishingStatement` (module `Langlands.Endoscopy.CoTempered.MixedKeyNonvanishing`)
as the theorem `packetNonvanishing`, with the universe parameters `u v w i g r o` of the
statement. The statement and its source (AGIKMS, the scalar part of Lemma 4.4.4 (1) as
used in §7.6 case (c)) are described in `MixedKeyNonvanishing.md`.

## The statement

Let `S : ECR.Spectrum C` be a spectrum, `P` a parameter and `L : S.PacketAt P` a packet.
Assume that the characters `S.theta P.group` are linearly independent, that the label map
of `L` is injective (`L.MultiplicityFree`), that `L.Occ` is nonempty, and, if
`C.kind P.group = .evenO`, that `S.ComponentTests P.group` holds and some determinant
twist `d : S.DetTwist P.group` has a packet action `d.PacketAction L`. Then
`S.connectedValue P L f ≠ 0` for some test `f : S.ConnectedTest P.group`.

## Helper lemmas

In the namespace `PacketNonvanishingProof`:

- `addChar_ne_zero`: a character `χ : AddChar M ℂ` of an additive group takes no value
  `0`, since `χ m · χ (-m) = χ 0 = 1`.
- `index_ne_zero`: the component index `ECR.Kind.index` (`2` for the even orthogonal
  kind, `1` otherwise) is nonzero in `ℂ`.
- `parity_one`: `parityCharacter 1 = -1`.

## Proof

Let `c j` be the coefficient `L.pairing j (mkQ (0 + s_ψ))` of the occurrence `j`, and
`T f = Σ_j c j · Θ_{label j}(f)` for a test `f`. Suppose, for a contradiction, that
`S.connectedValue P L f = 0` for every connected test `f`.

1. Every `c j` is nonzero (`addChar_ne_zero`), since `L.pairing j` is an additive
   character.
2. By the definitions `ECR.Spectrum.connectedValue` and `ECR.Spectrum.distribution`,
   `connectedValue P L f` is `(index)⁻¹ · T f.val`, and the index is nonzero
   (`index_ne_zero`). So `T` vanishes on connected tests.
3. `T` vanishes on all tests.
   - If the group is not even orthogonal, every point lies in the identity component
     (the field `connected` of `ECR.Spectrum`), so every test is a connected test.
   - For the even orthogonal group, `ComponentTests.split` (at the component `0`) writes
     every character value at a test `f` as the sum of its values at `f₀` and `f₁`, with
     `f₀` on component `0` and `f₁` on component `1`. The test `f₀` is a connected test,
     so `T f₀ = 0`. For `f₁`, reindex the sum by the permutation of the packet action
     (`Equiv.sum_comp`). The action keeps the coefficients: its rule `weight` multiplies
     them by `parityCharacter (det s_ψ)`, and `det s_ψ = 0`
     (`ECR.Parameter.det_sArthur`). By its rule `label` it replaces each label by its
     determinant twist, whose character on component `1` is `parityCharacter 1 = -1`
     times the original (`DetTwist.trace`, `parity_one`). Hence `T f₁ = -T f₁`, so
     `T f₁ = 0`, and `T f = T f₀ + T f₁ = 0`.
4. Since the labels are injective, the characters `Θ_{label j}` are linearly
   independent (`LinearIndependent.comp`). The combination `Σ_j c j • Θ_{label j}` is
   zero by step 3, so every `c j` is zero (`Fintype.linearIndependent_iff`). This
   contradicts step 1 at an occurrence, which exists by hypothesis.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
