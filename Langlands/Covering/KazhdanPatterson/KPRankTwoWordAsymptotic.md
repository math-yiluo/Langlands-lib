# Hecke words in the continuous cutoff

For an inducing family `v`, the functional `weylAtom v c m` evaluates each
word at parameter zero, weights the result by the common value of the
cross coefficients there, and multiplies the sum by $\pi/m$. This is the
point contribution from the paired pole in the Maass–Selberg diagonal.

`DiagonalExpansion.tendsto_word` assumes `IsPoleNumerator` for both cross
coefficients of the original family. Boundedness of each word on unitary
lines preserves absolute integrability of the truncated diagonal, slope,
constant density and paired pole. The weighted paired pole limit then
leaves the weighted point sum. `DiagonalExpansion.lineAsymptotic` transfers
this calculation to any family of cutoffs agreeing asymptotically with the
normalized weighted integrals. After removing `weylAtom` the common density
is the original constant density multiplied by $m^{-1}$.

`lineAsymptotic_of_weylCutoff` assumes a `WeylCutoff` for each word with all
four coefficients multiplied by the word in the first variable. The word
is differentiable by its trigonometric formula. Its derivative cancels
between the equal-sign terms because their diagonal values agree. Thus,
for each word and all sufficiently large radii, the diagonal agrees away
from zero with the original diagonal multiplied by the word. Equality of
the integrals supplies the comparison used above. No common threshold
across words is required.
