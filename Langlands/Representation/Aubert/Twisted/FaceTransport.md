# Component transport of terminal generators

For a continuous group automorphism \(\theta\), `Transport` records a
linear map \(T:A\to B\) satisfying \(T(gx)=\theta(g)T(x)\).
The component operator on the restriction of an extended representation
is an example. The construction here is internal to the comparison of
the extended action in AGIKMS Appendix B, §§B.4–B.5, with the connected
face construction in `General.FaceTerminal`.

For a parabolic family preserved by the automorphism, `Transport.term`
uses the normalized transport of sections and `Transport.onTerminal`
uses the signed action on the terminal quotient. If the permutation
\(a\) of root indices takes \(s\) to \(t\), `degree_single` shows that
a vector supported at \(s\) goes to the vector at \(t\) with the transported
value multiplied by the orientation sign of \(a\) on \(s\).
Indeed, in the coordinate formula for the twisted degree, the inverse
permutation takes \(t\) back to \(s\). All other coordinates vanish
because their inverse images differ from \(s\).

`onTerminal_into` composes this calculation with the quotient projection.
It applies to the specific generator maps `FaceStage.intoTerminal` and
allows any proof identifying the permuted cut with the chosen target.
