# Matching the centered character in an exterior step

For a real rank-two discrete series with induced parameter $d$ of exponent
$s$ and weight $w$, consider the centered segment of length $k+1$. Its
normalized parameter consists of two strings with entries
$$
s + k/2 \pm w/2 - j, \qquad 0\leq j\leq k.
$$
`centeredPairParameter` enumerates the two strings in ascending pairs.
`centeredPairParameter_strings` proves the multiset identity by splitting
each index into a position and a parity and reversing the positions.
At length one the enumeration is `Singleton.discretePair`.

`RealDualExteriorParameters` assumes unitary discrete data. It gives the
infinitesimal character of the fine induction in every order of the entries
with shifts `descendingShift`. It also gives a nonvanishing property for any
centered quotient of the raised discrete series of weight $w+1$. On that
quotient tensored with the degree $k+1$ dual exterior power with trace shift
$1/2$, every central element of value one at the indicated character acts
nontrivially.

The proof `realDualExteriorParameters` applies `realInducedSupportCharacter`
after removing the permutation from the support list. The block calculation
in `RealSegmentComplexStrings` gives precisely the stated multiset.
For the second assertion, `realSegmentQuotientWedge` and
`realShiftedWedgeModule` lower the raised upper string by one and shift
both strings by one half. The two lower endpoints agree with those of the
original centered parameter.
