# Galois transport of character restrictions in a tower

Let `k ⊆ ℓ ⊆ K` be a finite Galois tower for the relative extension `K/ℓ`, with `ℓ/k` and `K/k` Galois. Let `S` be a largest split subtorus of `T_ℓ`. The map `SplitPartCharacter.towerInclusion` includes `S_K` in the direct base change `T_K` through the torus comparison for the tower.

The kernel of restriction to `S_K` is stable under `Gal(K/k)`. A character in this kernel has zero trace over `Gal(K/ℓ)` by the split-part trace lemma. Conjugation permutes the elements of `Gal(K/ℓ)`, so trace commutes with the action of `Gal(K/k)`. Restriction of the trace multiplies the restricted character by the order of `Gal(K/ℓ)`, which can be cancelled in the character lattice of the split torus.

`SplitPartCharacter.restrict_galois_of_nsmul` applies this kernel calculation to a pair of characters of `T_K` whose restrictions agree after multiplying by positive integers. It identifies the restriction after transport and preserves the multiplier of the upper character. `SplitPartCharacter.exists_galois_restriction_multiple` supplies the positive-multiple test for any character of `S`, assuming that `T_K` is split. It lifts the character to `T_K` by surjectivity of restriction between split tori and descends the trace to `T_ℓ` using descent of invariant characters.

These character-lattice lemmas supply the transport used for the scalar-extension image of the apartment in Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §7.9.2.
