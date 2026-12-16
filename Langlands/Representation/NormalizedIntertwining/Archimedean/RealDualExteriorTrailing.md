# Separating the translated singleton at the bottom of an upper string

`SingleTranslation.RealDualExteriorTrailing` gives a sufficient condition for
`DualExteriorSeparation` in total exterior degree one. The first factor has
translation data `ExteriorStepEntry` for a unitary discrete singleton with
parameter $d$ and center $x$. The other is a centered quotient of length
$k+1$ on a unitary discrete block of weight $w\ge\max(2,k)$, with target
center $y$ and initial center $t=y-1/2$. Assume
\[
 \Re y-k/2+w/2 \le \Re x+\mathrm{weight}(d)/2.
\]
At the total target spectrum the singleton takes degree one and has its
prescribed central character.

The proof derives this criterion from `realDualExteriorPrefix` and the upper
support estimate in `ExteriorStepEntry`. The second factor takes degree at
most one. After shifting by $t$, its support therefore contains the first
$k$ members of the target upper string with multiplicity. Cancel this
submultiset from the combined support inequality. On the second factor's
target side only the bottom of the upper string and the entire lower string
remain. Their real parts are bounded by the displayed left side since
$w\ge k$. Consequently the singleton cannot retain the top exponent of its
raised, shifted spectrum. Its upper support estimate gives the degree and
the two strings, which `centeredPairParameter_strings` identifies with the
desired parameter up to permutation.
