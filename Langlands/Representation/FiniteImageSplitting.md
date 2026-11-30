# Fixed vectors and coinvariant kernels of a subgroup with finite image

Let `ρ` be a representation of a group `G` on a vector space `V` over a field `k`, and `S` a
subgroup of `G`. The module writes `V^S = fixedVectors ρ S` and
`I(S) = Representation.Coinvariants.ker (ρ.comp S.subtype)`. The second is the span of the
vectors `ρ g v - v` with `g ∈ S` and `v ∈ V`, the kernel of the projection onto the
`S`-coinvariants.

## Contents

- `mem_fixedVectors_iff` and `coinvariantsKer_le_iff` describe the two submodules by elements
  and by generators. `sub_mem_coinvariantsKer` gives `ρ g v - v ∈ I(S)` for `g ∈ S`.
- Both submodules depend only on the image `ρ '' S`. If `ρ '' S ⊆ ρ '' T`, then
  `V^T ≤ V^S` and `I(S) ≤ I(T)` (`fixedVectors_le_of_image_subset`,
  `coinvariantsKer_le_of_image_subset`). Equal images give equal submodules
  (`fixedVectors_eq_of_image_eq`, `coinvariantsKer_eq_of_image_eq`). In particular `V^S` is
  antitone and `I(S)` monotone in `S` (`fixedVectors_antitone`, `coinvariantsKer_mono`).
- `S` acts trivially exactly when `V^S = ⊤` (`fixedVectors_eq_top_iff`), and exactly when
  `I(S) = ⊥` (`coinvariantsKer_eq_bot_iff`).
- For a normal subgroup `S`, every `ρ g` with `g ∈ G` preserves `V^S` and `I(S)`
  (`apply_mem_fixedVectors`, `apply_mem_coinvariantsKer`).
- An intertwining map `φ : ρ → σ` carries `V^S` into `W^S` and `I(S)` into the corresponding
  submodule for `σ` (`map_fixedVectors_le`, `map_coinvariantsKer_le`).
- `isCompl_fixedVectors_coinvariantsKer`: if `k` has characteristic zero and `ρ '' S` is
  finite, then `V^S` and `I(S)` are complements, `V = V^S ⊕ I(S)`.

## The splitting

The proof of `isCompl_fixedVectors_coinvariantsKer` averages over the finite set
`F = ρ '' S` of operators, not over `S`, which may be infinite. `F` contains `ρ 1`, and left
and right multiplication by any `ρ g` with `g ∈ S` permute `F`. So
`e v = (1 / |F|) Σ_{x ∈ F} x v` is fixed by `S`, `e` is the identity on `V^S`, and
`v - e v = (1 / |F|) Σ_{x ∈ F} (v - x v)` lies in `I(S)`. Hence `V^S ⊔ I(S) = ⊤`. Every
generator `ρ g w - w` of `I(S)` is killed by `e`, and `e` is the identity on `V^S`, so
`V^S ⊓ I(S) = ⊥`. Characteristic zero makes `|F|` invertible in `k`.

This is the averaging argument used for representations of finite groups in characteristic
zero (as in the proof of Maschke's theorem, Serre, *Linear Representations of Finite Groups*,
§1.3, Theorem 1), applied to the finite group of operators `ρ '' S`.
