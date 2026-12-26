# Scalar tests and the scalar action from the direct induction

`StarDirectApplicationStatement` is a conditional application of the argument of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, Corollary 6.5.2 and §7. It gives three conclusions on the original local system.

* For each key in range, `StarTestsAt` supplies a marked scalar test above each inducing occurrence of every realized one-block count. In particular this includes (⋆), the image and top action, and the specialized equality of paths.
* `StarDistinguishedAt` gives the distinguished action at every key in range.
* `Scalar` holds at the key of every co-tempered parameter of the specified ambient group.

The implications used are `StarComponentLemmas`, ordered normalization, orbital and transfer matching, `StarDirectStepsStatement` with the row and power lemmas, and `StarUncutStatement`. The system is assumed to satisfy the packet and component tempered inputs, pairing bijections, trivial endpoint and standard range. One takes a common field, row models, the star and virtual relations for the assigned Aubert family, the spectral comparison in range and a bijection with the field labels.

On the degree restriction one assumes the ordered charts and analysis, and, given the component consequences `StarComponentInputs`, both `StarDirectModels` and `StarOneDiagram` for realized one-block counts in range. In particular the almost supercuspidal equation on the matched row, the non-initial comparison data and the marked diagram data remain hypotheses. The conclusion concerns the scalar part of Theorem 1.10.5(2) and does not include the distributional implication.
