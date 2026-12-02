# The universal central extension of the special linear group in rank one

The theorem `Langlands.Covering.BrylinskiDeligne.typeARankOneUniversalCentralExtension`
proves `Langlands.Covering.BrylinskiDeligne.TypeARankOneUniversalCentralExtensionStatement.{w, u}`.
For a field \(F\) in `Type u` that is infinite or finite of order greater than four and
different from nine, `typeASteinbergProjection 1 F` is a universal central extension
of \(\mathrm{SL}_2(F)\). The competing extensions have middle groups in `Type w`,
independently of `u`.

## Proof

`steinbergRankOneUniversal` gives a universal central extension
`SteinbergGroup.toTorusDefectQuotient D` for rank-one presentation data `D` whose
root indices are one root and its distinct opposite. For `D = typeASteinbergData 1`,
the rank branch is `.one`. The simple root \((0,1)\) differs from its opposite
\((1,0)\), and `TypeARankOne.root_eq_positive_or_opposite` shows that they exhaust
`TypeARoot 2`. The field hypothesis is the one required by `steinbergRankOneUniversal`.

The presentation theorem `typeARankOneSteinbergPresentation` makes the comparison
`typeATorusQuotientProjection 1 F` from the quotient to \(\mathrm{SL}_2(F)\) bijective.
`MulEquiv.ofBijective` gives the corresponding group isomorphism \(e\).

The private lemma `universal_mulEquiv_comp` transports a universal central extension
\(p:E\to G\) along a group isomorphism \(e:G\to G'\). The projection \(e\circ p\)
is a central extension by `IsCentralExtension.postcomp`. Given a competing projection
\(q:H\to G'\), applying `IsCentralExtension.postcomp` to \(q\) and \(e^{-1}\) gives a
central extension of \(G\).
The lift \(f\) from universality of \(p\) satisfies \(e^{-1}\circ q\circ f=p\).
Applying \(e\) gives \(q\circ f=e\circ p\). Conversely, applying \(e^{-1}\) to
\(q\circ g=e\circ p\) puts \(g\) under the original uniqueness property, so \(g=f\).

`typeASteinbergProjection_eq_comp` identifies the transported projection with
`typeASteinbergProjection 1 F`.

## Source

R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, AMS (2016),
`steinberg-2016-lectures-chevalley-groups`, SHA-256
`e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`.

Chapter 7 defines universal central extensions on printed p. 47 (PDF p. 60) and
gives Theorem 10 on printed p. 49 (PDF p. 62), with proof on printed pp. 50–51
(PDF pp. 63–64). Chapter 6, Theorem 8(b), printed p. 43 (PDF p. 56), presents the
universal Chevalley group in rank one by (A), (B′) and (C). Here (A) is root
additivity, (B′) is rank-one Weyl conjugation, and (C) is torus multiplicativity.
The table in Chapter 3, printed p. 30 (PDF p. 43), identifies the universal group
of type \(A_1\) with \(\mathrm{SL}_2\).
