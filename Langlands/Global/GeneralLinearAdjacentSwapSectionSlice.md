# The normalized Levi slices of the adjacent-swap restriction

Let \(\phi\) be a section induced from the ordered cuspidal realizations
\(T_i\) of `GeneralLinearBlockSection`. Fix an adjacent pair \(j,j+1\)
and a point \(l\) in the ambient standard maximal compact subgroup.
Write \(\iota\) for the matrix embedding of the two-block group associated
with the pair. With \(s_0=\texttt{adjacentSwapRestrictionExponent}\), the
restricted section is
\[
\psi(x)=|\det x|_{\mathbb A_F}^{s_0}\phi(\iota(x)l).
\]

`adjacentSwapLeviPullback` pulls a Levi function back along the insertion
of the pair \(j,j+1\), putting identity matrices in the other blocks.
For a two-block compact point \(\kappa\), the normalized Levi slice of
\(\psi\) at \(\kappa\) is the pullback of the normalized ambient Levi
slice at \(\iota(\kappa)l\). This ambient point belongs to the standard
maximal compact subgroup. The determinant twist is trivial on \(\kappa\)
and cancels the quotient of half-moduli on the Levi by
`inv_leviHalfCharacter_mul_adjacentSwapRestrictionExponent`.

The linear pullback takes each generator of the ambient span to the
product of the two retained cusp forms times the evaluations of the
other cusp forms at identity. The same calculation works with cusp forms
fixed by the local integral subgroups outside a finite set \(S\).

`adjacentSwapTwistedRestriction_isSection` combines the slice calculation
with the smoothness, right compact finiteness and unipotent invariance
from `GeneralLinearAdjacentSwapTwistedRestriction`.
`adjacentSwapTwistedRestriction_isSphericalSectionOutside` combines it
with the right invariance at each finite place outside \(S\).
In the two-block predicates the second cusp-form space is the
contragredient of the second input realization. Taking that input to be
the chosen contragredient of \(T_{j+1}\) gives the actual realization
\(T_{j+1}\) by symmetry and uniqueness of contragredients and
multiplicity one for cuspidal operator realizations, as formalized in
`dualRealization_dualRealization`.
