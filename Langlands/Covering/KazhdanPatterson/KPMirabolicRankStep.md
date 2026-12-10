# Character averaging in the covered mirabolic rank induction

The twisted quotient for the last-entry character of the column group carries an action of the preimage of the smaller mirabolic group. The Whittaker form descends through this quotient because its restriction to the column is the last-entry character. The ordinary quotient at a two-block cut also carries a column action, since the column normalizes the radical of the cut.

After lifting the smaller-rank vector, the proof uses its open stabilizer to find a neighbourhood of the standard row. It averages the lift against the last-entry character on the dual lattice box, preserving its Whittaker value. To test a translate in the quotient at a cut, it passes to the twisted column quotients indexed by rows. If the transformed row is outside the dual box condition, averaging kills its image. A row nonzero on the first block gives a nontrivial character on a column subgroup inside the cut radical and also forces vanishing. In the remaining case a block Levi representative realizes the row, and a stabilizer element places it at the standard row. Factoring through the column and the smaller mirabolic preimage then gives vanishing by induction. Finite Fourier inversion detects zero from all the twisted column quotients.

`exists_whittakerOrbitVector` uses the column average directly on vectors. It preserves all
evaluations by forms satisfying `IsWhittakerForm`. For a supported row, a stabilizer element
has the same row as the translating element, so their quotient factors into the column
and the predecessor. Whittaker covariance removes the column at the cost of a scalar
independent of the form. Repeating the argument reduces every evaluation of a translate to
a scalar times the initial evaluation. At rank zero the projection has trivial image and
its kernel acts by scalars, as assumed by the lemma.

The rank step follows the successive column quotients of Bernstein and Zelevinsky, *Induced representations of reductive p-adic groups I*, §3.1–3.5, pp. 450–452, source `bernstein-zelevinsky-1977-induced-i`, SHA-256 `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`.
