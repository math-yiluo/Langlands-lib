# The ordinary segment of two adjacent characters

Let $F$ be a nonarchimedean local field of characteristic zero and let
$\chi_0,\chi_1$ be smooth characters of its multiplicative group.
`rankTwoSegment` is the length-two segment beginning with the cuspidal class
of the character line for $\chi_1$, using the characteristic-zero realization
of the field. Its definition only uses the second line of the pair.

Suppose $\chi_0=\chi_1\nu$, where $\nu$ is the residue-normalized absolute
value. `rankTwo_segment_down` identifies the decreasing induction of this
segment with the ordinary principal series in the given order, and
`rankTwo_segment_up` identifies the increasing induction with the principal
series in reverse order. The proof compares the two factors directly. The
zeroth twist is the original line and the first twist has character
$\chi_0$ by compatibility of the two absolute value normalizations. Equality
of the factor representations gives the equivalences of the inductions.

`rankTwo_linear_segment_factors` applies `segmentSpecialConstituentExistence`
and `segmentZelevinskyConstituentExistence`. The special constituent is the
irreducible socle in decreasing order and the irreducible head in increasing
order. The Zelevinsky constituent is the head in decreasing order and the
socle in increasing order. The segment classification of essentially
square-integrable representations and
`JacquetLanglands.isEssentiallySquareIntegrable_iff_padic` give essential
square-integrability of the special constituent in the ordinary local
correspondence convention.
