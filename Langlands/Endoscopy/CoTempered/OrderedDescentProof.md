# Removing the common correction from the reflection comparison

`orderedDescent` proves `OrderedDescentStatement`. The statement has two parts: a single reflection comparison, and the matched inductions of an ordered row.

## The reflection comparison

The private theorem `OrderedDescent.reflection` proves the first part. Let `χ` be a character that is trivial on the identity component, and let `OrderedDescent.Reflection D χ F A T s` hold. So there is a connected model `N` and a terminal comparison `E` for `F`, and `E` satisfies the equation on the outside representative `D.ε` with discrepancy `χ D.ε`. That equation gives the twisted equivalence by `TerminalComparison.signedEquiv`, since `χ` is trivial on the identity component, which is the range of the restriction map.

For descent, postcompose the terminal functor with the twist by the inverse character `χ⁻¹` (`SmoothRep.twistFunctor`). Its kernel contains the identity component, which is open of index two, so the kernel is open (`ComponentAssignment.open_kernel`). The twist is trivial on the image of the restriction map, so the linear map giving the connected identification and its naturality square are unchanged. On the outside representative the two character values cancel. This proves `TerminalAction.Outside` with trivial discrepancy for the corrected functor, which is the third alternative of `AubertModel.Descent`. So the original connected model `N` descends, and its ordinary or componentwise pieces are kept.

## The matched inductions

Assume `OrderedImagesStatement` and the hypotheses of the second part. For each residual occurrence, `OrderedImages.Comparisons` needs an equivalence of the terminal object `C.fullObj n A` of the pulled-back induction with the induction twisted by the correction `Z.correction D`. When `p.t ≠ 1`, the hypothesis supplies it on the whole induction. When `p.t = 1`, apply the reflection comparison to the correction character `Z.correction D`, which is trivial on the identity component by `CenterRanks.trivial_on`, and take its twisted equivalence. So `OrderedImagesStatement` yields the label terms `OrderedTerminal.Terms` and the terminal induction comparison `TerminalAction.Induces`.

`MatchedInductions` then uses the given residual matching `e₀` and its label equation, and the terminal alternative. For a single block (`p.t = 1`), the reflection comparison at each residual occurrence gives the descended model, transported along the identification `OrderedImages.along` of the two groups.
