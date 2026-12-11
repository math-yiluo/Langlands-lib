# Positive characters with prescribed values on the split part of a parabolic pair

Module `Langlands.Representation.RealReductive.SplitPartPositiveCharacter`.

Let `R` be a real reductive group, realized in the units of a finite-dimensional real algebra
`𝔸` with positive involution `†`, and let `P` be a parabolic pair of `R` with split part
`𝔞 = P.splitPart` and Lie split component `𝔰 = R.lieSplitComponent = 𝔭 ∩ 𝔷(𝔤)` (Wallach 1988,
2.2.1, printed p. 48). The trace form is `B(X, Y) = traceForm X Y = Tr_{𝔸/ℝ}(L_{XY})`.

For `R` of inner type (`RealReductiveGroup.IsInnerType`), the module constructs, for a real
linear form `l` on `𝔞` that vanishes on the `B`-orthogonal complement of `𝔰`, a continuous
character `c : G → ℝ_{>0}` with `c(exp H) = e^{l(H)}` on `𝔞`. With `l = Re ν` this is the
positive character by which a basic representation `π_{δ,ν}` is the twist of the unitary
representation `π_{δ, i Im ν}`. Clozel–Delorme, *Le théorème de Paley–Wiener invariant pour les
groupes de Lie réductifs. II* (1990), printed p. 194, define the basic representations and note
that they are unitary for imaginary exponents; the twist by `c` is derived from that. The
module also proves that positive continuous characters are trivial on `⁰G` and on
`M = ⁰Z_G(A)`. Triviality on `N` holds for every continuous real character and is the
Library's `ParabolicPair.character_eq_one_of_mem_nilradicalSubgroup` (module
`Langlands.Representation.RealReductive.ParabolicInducingSlice`).

## Triviality of positive characters

- `eq_one_of_sq_eq_one_of_pos`: a positive real unit `x` with `x² = 1` is `1`.
- `RealReductiveGroup.character_eq_one_of_mem_zeroGroup`: a continuous character
  `c : G →* ℝˣ` with positive values is `1` on `⁰G`. Membership in `⁰G` gives `c(g)² = 1`.
- `ParabolicPair.character_eq_one_of_mem_zeroLeviSubgroup`: the same on `M = ⁰Z_G(A)`
  (`zeroLeviSubgroup`, the elements `m ∈ Z_G(A)` with `χ(m)² = 1` for every continuous real
  character `χ` of `Z_G(A)`; Wallach 1988, 2.2.2, printed p. 48), applied to the restriction of
  `c` to `Z_G(A)`.
- On the nilradical subgroup `N` every continuous real character is `1`. This module does not
  prove it: it is `ParabolicPair.character_eq_one_of_mem_nilradicalSubgroup` of the module
  `Langlands.Representation.RealReductive.ParabolicInducingSlice`, which conjugates `n ∈ N` by
  the powers of the regular unit of `P` towards `1`.

## Representing a linear form by the trace pairing

`ParabolicPair.exists_lieSplitComponent_traceForm`: if `l : 𝔞 → ℝ` is linear and `l(H) = 0`
for every `H ∈ 𝔞` with `B(H, X) = 0` for all `X ∈ 𝔰`, then there is `Z ∈ 𝔰` with
`l(H) = B(H, Z)` for all `H ∈ 𝔞`. This is finite-dimensional linear algebra: let
`Φ : 𝔰 → 𝔞*` be `Z ↦ B(·, Z)`. The hypothesis says that `l` annihilates the subspace of `𝔞`
annihilated by the range of `Φ`, so `l` lies in the double annihilator of the range of `Φ`,
which is the range itself (`Subspace.dualCoannihilator_dualAnnihilator_eq`).

## The positive character

`ParabolicPair.exists_positiveCharacter`: assume that `R` is of inner type
(`RealReductiveGroup.IsInnerType`: each `Ad(g)` extended to `𝔤_ℂ` is a product of
exponentials `exp(ad X)`), and let `l` be as above. Then there is a continuous homomorphism
`c : G →* ℝˣ` with positive values and `c(exp H) = e^{l(H)}` for every `H ∈ 𝔞`.

Proof. Take `Z ∈ 𝔰` with `l = B(·, Z)` on `𝔞`, and an integral weight basis `X_1, …, X_d` of `𝔰`
(`RealReductiveGroup.exists_integralWeightBasis`). For a group of inner type each `g ∈ G`
commutes with every `X ∈ 𝔰` in `𝔸`. Indeed `ad(Y)` kills the central element `1 ⊗ X` of `𝔤_ℂ`, so
every inner automorphism fixes it, so `Ad(g) X = X`. This is the lemma `commute_of_innerType` of
the module `Langlands.Representation.RealReductive.SplitComponentProductProof`, a private
declaration that this module opens with `open private`. Hence the weight characters
`χ_i = R.splitWeightCharacter b hcomm i : G →* ℝˣ` are defined and continuous. Write
`Z = ∑ a_i X_i` and set

`L(g) = ∑ a_i log |χ_i(g)|`, `c(g) = e^{L(g)}`.

`L` is additive and continuous (`characterLog_mul`, `continuous_characterLog`), so `c` is a
continuous positive character. For `H ∈ 𝔞`, which lies in `𝔭`, the logarithm of the weight
character is `log |χ_i(exp H)| = Tr(L_{X_i H})`
(`RealReductiveGroup.characterLog_splitWeightCharacter_exp`). Hence
`L(exp H) = Tr(L_{Z H}) = Tr(L_{H Z}) = B(H, Z) = l(H)`. Here `Z` commutes with `H`
because `Z` is central in `𝔤` (`RealReductiveGroup.commute_of_mem_lieSplitComponent`).
