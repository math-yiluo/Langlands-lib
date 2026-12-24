# Normalizing the stabilizer and the quotient together

`Langlands.Endoscopy.Tempered.NormalizeFrameStatement` is a derived measure
calculation for the regular orbital integrals in
[AGIKMS, Appendix D.4](https://arxiv.org/abs/2410.13504v3), pp. 188–189.
It allows a fixed choice of Haar measure on the ambient group and a
prescribed local measure in coordinates on the stabilizer. In particular,
these coordinates can be the Lie centralizer with its self-dual measure.

Suppose an orbit term $T$ has positive frame coefficient $a$ in the given
coordinates and write $\nu$ for its quotient measure. Then there is a term
$U$ on the same representative with quotient measure $a\nu$, frame
coefficient one, and weight $T.\mathrm{weight}/a$. Its unweighted orbital
integral is $a$ times that of $T$, so the weighted distributions agree.
The assertion includes equality of the actual quotient measures with the
stabilizer and measurable structure recorded in `OrbitTerm.quotientMeasure`.
