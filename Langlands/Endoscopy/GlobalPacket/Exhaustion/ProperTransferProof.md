# Two expansions with the same lift count

`properTransfer` takes the single-fibre identities from `fibreComparison`.
It constructs the ordinary comparison using `levelComparison`, `levelSums`,
`weylRegrouping` and `endoscopicRegrouping`. It retains the component forms,
fibres and descent hypotheses, choosing `classicalConstant` for the scale.

For a symmetric level test, use the given regular expansion and a matching
family with its stable expansion. Evaluate the component rows on that
family. In `LevelComparison.Ordinary` take both the value to remove and
the value to insert to be the actual component at the distinguished datum.
Pointwise, `LevelSums.replace` then leaves the entire family unchanged.
The first conclusion of the ordinary comparison gives the regular sum.
Cancelling subtraction and addition of the same number in its second
conclusion gives the full weighted sum in `ProperExpansions`.
