# Using local basis choices at finite places

`kottwitzRankSignLocalReduction` proves
`KottwitzRankSignLocalReductionStatement`. Fix a number field, a finite
place and the local group and quasi-split presentation in the conclusion.
`Global.CompletionPadic.topologicalData` supplies the nonarchimedean
local-field structure on the valuation completion. Apply the premise to
obtain a pair of Killing diagonals over this field with equal determinant
square classes and Hasse product equal to the rank sign.

By `KottwitzHilbert.relative_finite`, the relative sign in the conclusion
can be evaluated by the norm test over the same field. The two given
number-field lists become Killing diagonals there by hypothesis.
`KottwitzHilbert.relative_eq_of_diagonals` compares their corrected sign
with the Hasse product on the chosen pair. This is the required rank sign.
