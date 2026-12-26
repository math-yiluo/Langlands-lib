# Proof of the diagonal and Whittaker identities

`signedDirections` proves `SignedDirectionsStatement`. For indices starting
at zero write $i^*=n-i$. The diagonal entries of $a(t)$ are
$t^i/t^{i^*}$, mapped into $E$. Reversing the index inverts an entry and
the coefficient involution fixes the base field. The formula
`glTwist_entry` now gives $\theta(a(t))=a(t)$. Dividing the entries at
$i,j$ gives the weight $t^{2i-2j}$ for conjugation. These scalars are
nonzero and equal to one on the diagonal, so conjugation preserves the
equations defining both triangular factors in both directions.

Closedness follows from the closed matrix conditions. Local constancy of
the character follows by composing the locally constant additive character
with the continuous sum of adjacent entries. On the upper unitriangular
subgroup, `upperTwist` and `standardCharacter_trace_upperTwist` give the
required element and equality of characters. The inverse of a lower
triangular element is lower triangular, and reversing both indices after
transposition preserves the same vanishing conditions.

Apply `Langlands.Endoscopy.Tempered.exponentialSupport` (module
`Langlands.Endoscopy.Tempered.ExponentialSupportProof`) before
conjugation. This gives both
membership criteria on a neighborhood independent of $t$. For $X$ strictly
upper triangular, `SplitBC.Pinned.upper_nil` gives nilpotence and the
exponential agrees with the finite nilpotent exponential. Its first
superdiagonal is that of $X$ by `SplitBC.Pinned.exp_entry`. Every such
entry acquires the factor $t^{-2}$ under conjugation. Sum them and use
$F$-linearity of the trace to get the character formula.
