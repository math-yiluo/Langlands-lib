# Speh representations twisted by complex determinant powers

For `z ∈ ℂ`, `complexPowerUnits T z` is the character `x ↦ |x|^z` of `F^×`; composed with the
determinant it is the character `|det|^z` of `GL_n(F)` (`complexPowerUnits_comp_determinant`),
whose absolute value is `|det|^(Re z)` (`norm_determinantComplexPower`).

- `scalarUniformizerNorm_characterTwist`: twisting a cuspidal class `ρ` by `|det|^z` changes
  its scalar-uniformizer norm as the real twist by `Re z` does. The proof computes the
  central character of the twisted representative.
- `segmentCharacterTwist_twist` and `spehSegmentMultisegment_characterTwist`: the twist by a
  character commutes with real twists of segments, hence with the centered multisegment.
- `HasCenter.characterTwist`: the twist by `|det|^z` of a segment with center `c` has center
  `c + Re z`.
- `exists_complexTwist_spehHead`: if `S` is a Langlands head of the centered multisegment of
  length `k` of a segment `Δ` with center `c` and special head `γ`, then
  `S ⊗ |det|^z` is a Langlands head of the centered multisegment of length `k` of a segment
  `Δ'` with center `c + Re z`, whose special head is `γ ⊗ |det|^z`. The proof uses the
  compatibility of segment heads and of multisegment heads with character twists
  (`segmentConstituentCharacterTwistCompatibility` and `characterTwist_forward` of
  `MultisegmentConstituentCharacterTwistCompatibilityProof`).

These lemmas let the blocks `J[s_0]`, `J'[s_1]` of Mœglin–Waldspurger (1989), §I.5, be
treated as Speh representations with centers `Re s_0` and `Re s_1`.
