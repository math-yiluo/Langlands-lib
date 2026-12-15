# Complex supports in a single real segment

Let the segment have length $r=k+1$, twist $s$, and complex character data
of exponent $a$ and weight $w$. Put $h=a+k/2$.
`SingleTranslation.segmentDiagonal` gives the two unnormalized entries
$h-w/2-m+1/2$ and $h+w/2+m-r+1/2$. They are chosen so that the extremal
correction $+m,-m$ cancels the increase in the discrete parameter.

`SingleTranslation.RealDiagonalSingleStringsStatement` identifies the support
after this correction, subtraction of the ambient half-sum, and addition of
$s$ with the original segment spectrum. `realDiagonalSingleStrings` counts the
occurrences of each index in the two halves of the exterior coefficient, then
uses `halves_sum` to reverse each half. The second half yields the descending
string starting at $h+s+w/2$ and the first yields the one starting at
$h+s-w/2$. At $m=0$, `realDiagonalSingleStrings_zero` removes the zero weight
from the formula.

For real character data, `realDiagonalFixedCharacter` proves the fixed block
condition for a line with diagonal scalar equal to the exponent. Reversing the
indices gives the single descending string. `realDiagonalScalarCharacter`
gives the central action, and `realDiagonalScalarSpectrum` supplies the bound
with the extra unchanged string.
