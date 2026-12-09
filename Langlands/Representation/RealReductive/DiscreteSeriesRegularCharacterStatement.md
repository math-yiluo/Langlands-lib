# DiscreteSeriesRegularCharacterStatement

`Langlands.RealReductive.DiscreteSeriesRegularCharacterStatement` states the
existence of a regular character function for an irreducible discrete
series \(\pi\) modulo the split component \(A_G\) of a linear real
reductive group of inner type. The split component acts by \(\chi^{-1}\)
and the centre of \(G\) acts by \(\omega\). Fix a Haar measure \(\mu\) on
\(^{0}G=\ker H_G\) for the discrete-series condition and the trace identity.

The function \(\Theta\colon {}^{0}G\to\mathbb C\) satisfies
`IsRegularCharacterFunction π χ μ Θ`. It is continuous on the regular
set defined by the Weyl discriminant. For every \(f\) in
`TestFunction R χ`, the product \(f\Theta\) is \(\mu\)-integrable on
\(^{0}G\) and its integral is the trace of the integrated action of \(f\)
there. The same representative satisfies
\(\Theta(zg)=\omega(z)\Theta(g)\) for every \(z\in Z(G)\cap{}^{0}G\)
and \(g\in{}^{0}G\).

The statement implements S13.1 of the real reductive groups design note.
For connected linear reductive groups, Knapp, *Representation Theory of
Semisimple Groups* (1986), Theorems 10.2 and 10.36, pp. 334 and 372,
gives the trace distribution and its locally integrable representative.
Wallach, *Real Reductive Groups I* (1988), §§8.1.1–8.1.2, pp. 290–292,
constructs the trace distribution for the real reductive class with
finitely many components. His Theorem 8.4.1, p. 311, gives regularity
for an invariant distribution finite under the centre of the universal
enveloping algebra.
The trace identity gives the covariance almost everywhere by central
translation. Continuity gives it on the regular set, and choosing zero
on the singular set gives it there as well.
