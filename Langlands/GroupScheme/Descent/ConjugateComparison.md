# Conjugating comparisons between groups over different bases

Suppose that groups \(H/B\) and \(G/C\) become isomorphic over \(S\),
with structure maps \(b:S\to B\) and \(c:S\to C\). Let \(a:S\to S\)
be an endomorphism over both bases. For an isomorphism \(e:H_S\to G_S\),
`Descent.conjugateComparison` is the pullback of \(e\) by \(a\),
identified with another isomorphism \(H_S\to G_S\) by the canonical
pullback comparisons.

Consider test schemes \(X,Y\) over \(S\) with a map \(d:Y\to X\) over
\(a\). Let \(x,y\) be points of \(H_S\) on \(X,Y\), respectively. If
the projections to \(H\) satisfy \(\bar y=\bar x\circ d\), then the
projections to \(G\) satisfy
\[
  \overline{(a^*e)(y)}=\overline{e(x)}\circ d.
\]
To prove this, the two projections of a pullback identify the point of
\(H_S\) obtained from \(y\) by the inverse comparison with \(x\circ d\).
The first projection of the pullback of \(e\) then gives the formula.
Naturality of the pullback comparisons also shows that conjugation
preserves squares with vertical maps defined over \(B\) and \(C\).

`Descent.conjugateTowerComparison` gives both properties when \(H_S\)
is formed in two steps along \(S\to T\to B\). It suffices for \(a\) to
fix the composite \(S\to B\) and the map \(c\). The proof uses the
canonical comparison with direct base change and its compatibility with
the successive projections. This version applies to a split model
extended first to an integral ring and then to a field, compared with
a form extended from a ground field.
