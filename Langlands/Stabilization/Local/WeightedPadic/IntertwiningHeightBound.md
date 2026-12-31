# Character bounds on a twisted height fiber

`StandardChart.HasDecay` isolates an estimate on representatives of the
radical quotient. There is an unramified character \(d\) of the ordinary
Levi and a real function \(w\ge 1\) with compact sublevel sets such that
one can choose a representative \(y=i(m)uk\) of each class with
\( |d(m)|w(y)\le B\) for every such decomposition of that representative.
This form of the estimate comes from restricting opposite radical decay
to a single character.

`HasDecay.compact` deduces compactness at fixed twisted height. First,
left multiplication by an element of the source radical changes only
the radical coordinate, so \(|d(m)|\) is bounded for all representatives.
The [adjoint action](IntertwiningCone.md)
preserves the two radicals and acts on the Levi by its given automorphism
\(\beta\). Applying it to a decomposition changes the compact factor.
Decomposing the image of that factor again gives a correction in
the Levi. The possible corrections are in a compact set by the closed
embedding of the product of Levi and radical. Induction then bounds
\(|d(\beta^i m)|\) for each fixed \(i\).

By `StandardChart.average`, the product of these absolute values over a
full period is a positive function of the twisted height alone. At fixed
height the upper bounds on the remaining factors therefore bound the
first factor away from zero. The chosen representatives have bounded
\(w\), so the fiber lies in the quotient image of a compact set. It is
closed by local constancy of `qHeight`, which finishes the proof.
