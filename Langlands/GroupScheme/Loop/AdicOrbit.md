# Lifting the identity along a smooth section orbit

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 3.5.4,
p. 45, obtains a conjugating element reducing to the identity by
smoothness of the regular orbit. Here the lifting uses the orbit
map of the section itself and applies to any ring \(R\) complete for
an ideal \(I\).

Suppose \(G\) acts on \(Z\), the map \(\chi:Z\to C\) is invariant,
and \(\varepsilon:C\to Z\) is a section. Assume that
\((g,c)\mapsto g\varepsilon(c)\) is smooth and affine. If \(y\)
has invariant \(a\) and agrees with \(\varepsilon(a)\) modulo \(I\),
`conjugator` selects a group element \(g\) with
\(g\varepsilon(a)=y\) and \(g\equiv 1\pmod I\).

The pullback of the orbit map along \(y\) is smooth and affine over
\(\operatorname{Spec}R\). The pair \((1,a)\) gives a point of that
pullback modulo \(I\). The lifting theorem for smooth affine points
over adically complete rings gives a lift with this prescribed reduction.
Composing with \(\chi\) identifies its second coordinate with \(a\).
Its first coordinate therefore has both required properties. The
argument does not require \(R/I\) to be a field.
