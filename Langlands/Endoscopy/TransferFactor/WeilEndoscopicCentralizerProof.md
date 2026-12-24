# The centralizer of `γ_H` lies in `T_H`, Weil-type group: proof

Module `Langlands.Endoscopy.TransferFactor.WeilEndoscopicCentralizerProof`.

`Langlands.Endoscopy.TransferFactor.Weil.endoscopicCentralizerLeTorus` proves
`Weil.EndoscopicCentralizerLeTorusStatement.{u}` (module
`Langlands.Endoscopy.TransferFactor.WeilRelativeSteps`). Take a quasi-split `G`, data satisfying
`Weil.IsQuasiSplitTransferData`, a strongly regular `γ_G ∈ G(F)` and an admissible choice `c` for
`(γ_H, γ_G)` (`IsQuasiSplitChoice`). Then every `g ∈ H(K)` commuting with `γ_H` lies in the image
of `T_H(K)` (`CentralizerLeImage`). So `γ_H` is strongly regular in `H` when it is strongly
`G`-regular: this is the remark of Langlands–Shelstad, *On the definition of transfer factors*,
Math. Ann. 278 (1987), §1.3.

## Route

The proof is the argument of `endoscopicCentralizerReduction` (module
`Langlands.Endoscopy.TransferFactor.EndoscopicCentralizerReductionProof`), whose page describes it
in detail. Its three hypotheses are theorems of the Library:

- `regularCentralizerNormalizer` proves `RegularCentralizerNormalizerStatement`
  (Springer–Steinberg, *Conjugacy classes*, II.4.1(a));
- `conjugatingIsoMaximalTorus` proves `ConjugatingIsoMaximalTorusStatement`;
- `conjugatingIsoRoots` proves `ConjugatingIsoRootsStatement`.

The centralizer of `γ_T` in `G(K)` lies in `T(K)` by `Weil.choiceCentralizerLeTorus`
(module `Langlands.Endoscopy.TransferFactor.WeilChoiceCentralizerProof`). The work over `K` is
done by the Library lemma `mem_range_of_commute_of_regular`. In outline: the roots of `T` are
regular at `γ_T`, and the roots of `H` are pullbacks of roots of `G`. So `g` normalizes `T_H`. Its
Weyl element is carried to a Weyl element of `T_K` that fixes `γ_T`, which is therefore trivial.
Hence `g` centralizes `T_H`, and so lies in `T_H`.

## Contents

- `Weil.transported_coroots`: the form of `transported_coroots` for
  `Weil.IsQuasiSplitTransferData`. For an admissible choice `c` there is a conjugating
  isomorphism `e` from the torus of the pinning `dH` to `T_{H,K}` (field `dualTorus_eq`). The
  transport of cocharacters `X_*(T_{dH}) → X_*(T_K)` along `e` and the embedding `T_H → T` is
  injective. It carries each coroot of the pinning of `H` to a coroot of `T` coming from `H`,
  through an embedding of index sets. The proof is that of `transported_coroots`. The splitting
  `IsLGroupSplitting D.group dH q jH xH sH` is the last component of the field `dualH` of
  `Weil.IsQuasiSplitTransferData`. The field `deltaIIITwo` of `IsQuasiSplitChoice` supplies the
  properties used of the embedding `c.dualTorus` of `T̂` in `Ĝ`: it is injective, it has the
  centralizer property `centralizer_le`, and it describes the roots (`roots_eq`).
- `Weil.endoscopicCentralizerLeTorus`: the proof of the statement. It follows
  `endoscopicCentralizerReduction` line by line. The fields `reductive` and `reductiveH` of
  `Weil.IsQuasiSplitTransferData` give that `G` and `H` are connected reductive, and
  `Weil.transported_coroots` replaces `transported_coroots`. The rest reuses the Library lemmas
  `mem_range_of_commute_of_regular`, `commute_iff_basePoints`, `mem_range_iff_basePoints`,
  `affinePointsTarget_galoisExtend` and `eq_zero_of_embedding_comp_eq_zero` of
  `EndoscopicCentralizerReductionProof`.
