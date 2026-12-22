# Rational diagrams for regular matching pairs

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §2.6,
p. 125, passes between a correspondence of regular classes and a
diagram with rational tori. In §5.4, p. 152, the proof first excludes
matching pairs when there is no diagram at the torsion part of the
compact argument. The latter step invokes §3.2 of the twisted
endoscopy manuscript, p. 26.

`DiagramExistenceStatement` formulates these implications in the two
charts of `DiagramCentralCocycle`. The field is a characteristic-zero
nonarchimedean local field in `Type`. The pinning and fixed regular
cocharacter refer to the reference torus of `DiagramReference`.
Rationality of \(\gamma\) and \(\delta\) means `RationalH` and
`Rational`, respectively, the latter applied to the coordinate at the
chosen origin. Regularity here requires commutativity of the full
geometric centralizers. On this locus the assertion is
\[
  \texttt{GeometricPair}(\gamma,\delta)
    \quad\Longleftrightarrow\quad
  \delta\in\texttt{diagramLocus}(\gamma).
\]
In particular the forward implication must produce the rational tori,
the transporters in the simply connected covers, the rational first
transport and the rational quotient of `DiagramFrame`.

For compact \(\gamma=u_0\epsilon\) the second assertion assumes that
the factors commute, \(u_0\) is Galois fixed and topologically
unipotent, and \(\epsilon\) has finite order prime to the residue
characteristic. If `diagramLocus` at \(\epsilon\) is empty, the set
of rational regular \(\delta\) satisfying the geometric equation at
\(\gamma\) is empty. The decomposition is an input, as in §5.1,
p. 147, where \(u_0=\exp(Y)\). No neighborhood size enters the
statement.

## Descent argument

For the forward implication, take \(g,h\) carrying the points to
\(i(a)\dot\theta,j(\xi(a))\) in the reference position. The Galois
comparison in `DiagramMatchingTransportStatement` is designed to
provide \(c\) in the simply connected derived cover of the neutral
fixed group. Denote its image by \(k\). Then
\[
 S=g^{-1}Tg,\qquad S_0=k^{-1}Tk,\qquad U_1=h^{-1}Uh
\]
are Galois stable, using surjectivity of the quotient for \(U_1\).
They descend as maximal tori. The equality of the actions on \(T\)
makes conjugation by \(k^{-1}g\) rational from \(S\) to \(S_0\).
The quotient identity gives rationality of
\(\operatorname{Int}(h^{-1})\xi\operatorname{Int}(g)\) on \(S\).
Transport the restriction of \(\theta\) on \(S_0\) back to \(S\),
which is possible since \(\theta(k)=k\). The neutral fixed torus
contains the transported regular cocharacter over the algebraic
closure, so its centralizer is \(S\). The quotient kernel description
transports from `DiagramReference.quotient`.

Choose lifts of \(k^{-1}g\) and \(h\) to the respective simply connected
derived covers modulo the centers. If \(k^{-1}g=g_1 z\) with \(z\)
central, absorbing \(z\) replaces \(i(a)\) by
\(z^{-1}i(a)\theta(z)\). This changes the torus coordinate by an
element of \((1-\alpha)T\), preserving its quotient. The central
factor on the endoscopic side cancels under conjugation. This gives
the equations required by `DiagramFrame.Joins`. The reverse implication
and the passage from absence of a diagram at \(\epsilon\) to absence
at \(\gamma\) are precisely the corresponding parts of
`DiagramRemovalStatement`.
