# Descent of smoothness for the transporter

`sectionOrbitPairs` proves `SectionOrbitPairsStatement`. In Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Lemma 2.1.1, p. 30,
the map on the regular locus sends \((g,z)\) to \((z,gz)\). Here
`actionPair` has the opposite order \((gz,z)\), obtained by
interchanging the factors of the fibre product.

Write \(p(g,c)=g\epsilon(c)\). Pull \(p\) back along the second projection
of \(Z\times_C Z\). The result is an fpqc cover since \(p\) is smooth,
surjective and quasi-compact.

On this cover a pair has the form \((x,h\epsilon(c))\).
The equality \(\chi p(g,c)=c\) from `sectionOrbit_comp` identifies the
parameter with \(\chi(x)\). The lemma `isPullback_actionPair_of_translate`
works for any base where such a lift of the second point has been given.
It identifies the base change of `actionPair` with the pullback of \(p\)
along the first point. A lift \(x=g\epsilon(c)\) gives the transporter
\(gh^{-1}\). Conversely, a transporter \(t\) gives \(g=th\). The proof
constructs the limiting cone, checking its projections and uniqueness
with the group and action laws.

The second pullback of \(p\) is smooth and surjective by base change.
`sectionOrbitPairs` applies fpqc descent for these two properties to
the first cover.
