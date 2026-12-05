# Finite double cosets of the chart level

The module `Langlands.Shimura.Satake.ChartFiniteCosets` proves `finite_doubleCosets`
in the namespace `Langlands.Shimura.KottwitzUnramified.Satake`. For an unramified
chart at a place \(p\) unramified in \(K\), it shows that \(K_p\mu(p)K_p\) contains
finitely many left cosets \(gK_p\) for every cocharacter \(\mu\).

## Mathematical origin

This is the finiteness of the double-coset support used in Cartier,
*Representations of \(p\)-adic groups: a survey*, Corvallis I (1979),
§4.1 (printed pp. 145–146). The module gives a matrix-coordinate proof for
the integral level of an unramified chart.

## Proof

For each completed integer ring, compactness follows from
`Langlands.Global.isCompact_adicCompletionIntegers`. Its quotient by a power
of the maximal ideal is finite because that ideal is open. The proof bounds
the valuation of a difference in the \(N\)-th power by \(\exp(-N)\), using
the discreteness of the value group.

Choose \(N\) at least \(\mu_w(i)-\mu_w(j)\) for every place and pair of indices.
If \(k,k'\) in the level have the same coordinate reductions, the entries of
\(k^{-1}k'-1\) have valuation at most \(\exp(-N)\). Conjugating by
\(\mu(p)^{-1}\) and \(\mu(p)\) then gives an integral matrix. The same argument
with \(k,k'\) exchanged gives an integral inverse, so the two points
\(k\mu(p)\) and \(k'\mu(p)\) represent the same left coset. The finite product
of the coordinate quotient rings thus parametrizes a finite set containing
all the left cosets in the double coset.
