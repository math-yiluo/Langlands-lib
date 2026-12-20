# Weighted packet characters on the full even orthogonal group

The module `Langlands.Endoscopy.CoTempered.PairedComponents` proves
`Langlands.Endoscopy.CoTempered.PairedExtension.full_character`. This is the
component step in the proof of AGIKMS Lemma 6.3.1 (1) (arXiv:2410.13504v3,
p. 107). There the twisted trace of the proposed residual operator is compared
with (ECR2) for `ψ₀`, and for a full even orthogonal residual group that
comparison has to be made on both components.

## Statement

Fix a packet table `B`, a key `x`, an element `s` of the component group
`A (B.P x).I`, and a weight `z c` for each class `c` in the support of the
packet. The weighted sum is

`m⁻¹ · ∑_j ⟨sψ, j⟩ · z(c_j) · Θ_{π_j}(h)`,

where `j` runs over the occurrences of the packet, `c_j` is the class of `j`
and `π_j` its label. Here `m` is the row index, two in the even orthogonal
case (including the formal split `O₀` endpoint) and one otherwise.
The sign `⟨sψ, j⟩` is `B.sign x j (B.P x).sArthur`. The
theorem compares this sum with the packet distribution at `s`, i.e.
`B.S.distribution (B.P x) (B.packet x) s h`, the normalized sum of the
pairings at `s + sψ` times the characters.

Two hypotheses suffice.

- **`hs`.** The two agree for every test `h` that satisfies the support clause
  `B.S.Support (B.P x) s h` of (ECR2). For a full even orthogonal group, this
  clause asks that `h` vanish off the component of `G` fixed by the determinant
  of `s`.
- **`cov`.** In the full even orthogonal case the following hold.
  - Tests split into components (`ECR.Spectrum.ComponentTests`).
  - There is a determinant twist with a packet action
    (`ECR.Spectrum.DetTwist`, `DetTwist.PacketAction`).
  - The weights change by the sign `(-1)^{det s}` along the permutation of
    occurrences.

The two sums then agree for every test.

## Proof

- **Other kinds.** If the group is not full even orthogonal, the support
  clause is empty and `hs` applies directly.
- **Splitting the test.** In the even orthogonal case, `ComponentTests.split`
  writes `h` as `h₁ + h₂` at the level of all characters. Here `h₁` lies on
  the component `det s` and `h₂` on the other component.
  `ECR.Spectrum.support_of_component` shows that `h₁` satisfies the support
  clause, so `hs` gives the identity at `h₁`.
- **The weighted sum vanishes at `h₂`.** Let `F j` be the `j`-th summand at
  `h₂`. Apply the permutation `a.perm` of occurrences.
  - The Arthur sign is unchanged, because the pairing changes by
    `(-1)^{det sψ}` and `ECR.Parameter.det_sArthur` gives `det sψ = 0`.
  - The weight changes by `(-1)^{det s}` (hypothesis `cov`).
  - The character on the component `det s + 1` changes by
    `(-1)^{det s + 1}` (`DetTwist.trace`).

  So `F (a.perm j) = -F j`. Reindexing the sum by `a.perm` gives
  `∑ F = -∑ F`, hence `∑ F = 0`.
- **The distribution vanishes at `h₂`.** The distribution at `s` is the
  normalized weighted value at `s + sψ` of the trivial formal character
  (`ECR.Spectrum.weightedValue_single`). It vanishes at `h₂` by
  `DetTwist.PacketAction.vanish`, because `det (s + sψ) = det s`.
- **Conclusion.** The weighted value is additive in the test
  (`ECR.Spectrum.weightedValue_add_test`). Hence both sides equal their values
  at `h₁`, and these agree.
