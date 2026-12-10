# The central exponent of a basic representation

Module `Langlands.Representation.RealReductive.Bridge.BasicCentralExponent`.

The holomorphy of covariant traces of basic representations
(`InducedTraceHolomorphyStatement`) is stated for continuous parameters `ν` satisfying a
covariance condition on the central split Lie algebra `𝔞_G`: `exp ν(H) = χ(exp H)⁻¹` for
`H ∈ 𝔞_G`, where `χ` is the character of the split component by which the test functions are
covariant. This module derives that condition from the central character of `π_{δ,ν}`, and shows
that the central character is unchanged along directions vanishing on `𝔞_G`. Both results use
the formula `ω(m exp H) = ω_δ(m) exp ν(H)` for the central character of a basic representation,
which is part of `BasicCentralCharacterStatement` (a hypothesis `hS84` of the results below).
The content is internal to the Library.

## Results

- `HasCentralCharacter.eq_of_nontrivial`: two central characters of a representation on a
  nonzero space agree.
- `ParabolicPair.exp_centralSplit_eq hR hS84 hcen P hδ ωZ hωZ χ hχ H`: let `R` be of inner
  type with central split component (`hcen`), let `(P, δ, ν)` be basic data with
  `π_{δ,ν}` nonzero, and let the centre act on `π_{δ,ν}` by `ωZ` with
  `ωZ z = χ(z)⁻¹` on the split component. Then `exp ν(H) = χ(exp H)⁻¹` for every `H ∈ 𝔞_G`.
  Proof: by `BasicCentralCharacterStatement` the centre acts on `π_{δ,ν}` by a character `ω`
  with `ω(m exp H) = ω_δ(m) exp ν(H)`, where `ω_δ` is given by
  `IsBasicData.exists_centralCharacter`; apply it to `exp H = 1 · exp H` and compare with `ωZ`
  by the previous item.
- `ParabolicPair.subsingleton_normalizedInduction`: the space of `π_{δ,ν}` is zero for one
  parameter exactly when it is zero for every parameter. All `π_{δ,ν}` act on the same space of
  the compact picture.
- `ParabolicPair.hasCentralCharacter_add hR hS84 P hδ ω hω α hα`: if `π_{δ,ν}` has central
  character `ω` and `α` vanishes on `𝔞_G`, then `π_{δ,ν+α}` has central character `ω`. By the
  formula above the central character only depends on `ν` restricted to `𝔞_G`.
