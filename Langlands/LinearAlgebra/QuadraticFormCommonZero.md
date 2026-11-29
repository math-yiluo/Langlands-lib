# Common zeros of quadratic forms over a field with square roots

`QuadraticFormCommonZeroStatement` gives a nonzero common zero of \(r\)
quadratic forms on a finite-dimensional vector space over a characteristic-zero
field in which every element has a square root. The dimension must exceed
\(1+2+\cdots+r=r(r+1)/2\).

For \(r+1\) forms, induction finds a nonzero vector \(x\) on which the
first \(r\) vanish. If the last form also vanishes there, this suffices.
Otherwise let \(W\) be the kernel of the map given by all \(r+1\) polar
pairings with \(x\). It has codimension at most \(r+1\). The last polar
self-pairing is twice the last form evaluated at \(x\), so \(x\) is outside
\(W\). Induction inside \(W\) supplies a second nonzero common zero \(y\)
of the first \(r\) forms. The first \(r\) forms vanish on \(t x + y\) for
all \(t\). A square root of the negative ratio of the last form at \(y\)
to its value at \(x\) determines \(t\) so that the last form vanishes as
well. Since \(y\) is nonzero in \(W\) and \(x\) is outside \(W\), the
resulting common zero is nonzero.

This proves the exercise used in Platonov and Rapinchuk, *Algebraic Groups
and Number Theory* (1994), §6.8, proof of Proposition 6.24, printed p. 391.
