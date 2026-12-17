# Neutralization over the value of an invariant

`SectionOrbitGerbeStatement` gives a general form of the fibrewise
argument in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§2.2, Proposition 2.2.1, printed p. 31. It uses a smooth orbit cover
as in §2.1 and keeps track of the parameter of the chosen section.

Let a smooth affine group scheme \(G/S\) act on a separated \(Z/S\)
and on an equivariantly embedded open \(i:R\to Z\). Let
\(\chi:Z\to C\) be invariant with section \(\epsilon\) lifting to
\(s:C\to R\). Suppose the orbit map of \(\epsilon\) factors through a
smooth surjection \(p:G\times_S C\to R\).

For each \(c:T\to C\), `orbitPoint s c` is the corresponding section of
\(R_T\). `OverParameter` asks that the composite of the equivariant
map of a quotient object with \(i\) and \(\chi\) equal \(c\) pulled
back to its torsor. `NeutralOverParameter` asserts that the fppf
torsors for \(c^*(\epsilon^*I)\), with \(I\) the universal stabilizer,
map fully faithfully into `QuotientObject.Fiber G R T`. The functor
has the natural frame maps specified in `IsOrbitInduction`. Its
essential image is the quotient objects over \(c\), equivalently those
with a frame fppf locally at the chosen section. The assertion is made
separately for each \(T,c\).
