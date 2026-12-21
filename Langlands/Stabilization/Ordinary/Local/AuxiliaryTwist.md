# Descent of the central correction for the auxiliary embedding

`AuxiliaryTwistStatement` isolates the group calculation in Arthur,
*A stable trace formula III*, §6, Lemma 6.2, pp. 79–84. On p. 78
Arthur points out that the auxiliary embedding must restrict to the
specified inclusion on the dual group. The statement produces an
automorphism fixing that subgroup pointwise.

## Data and normalization

In the notation after the reduction on pp. 78–79, take \(L\) to be the
matrix model of \({}^LG'\) in the ambient representation, with projection
to \(W\). Its dual group is the kernel of this projection, and \(T\)
is a commutative subgroup of that kernel. In the application \(T\)
is the dual maximal torus. The characters \(R\) detect centrality in
the sense that their common kernel lies in the center of the dual group.
For a connected reductive dual group one uses the simple roots here.

The split projection \(p:X\to W\) models the extended Weyl group
\(\Omega'\rtimes W_F\) of pp. 81–82, with section \(\sigma\) and a
generating set \(S\) of its kernel. In matrix coordinates \(n'\)
represents the lifted endoscopic normalizer section after embedding
and \(n\) the ambient section pulled back to \(X\). Both have multiplication
errors in \(T[2]\). Further hypotheses say that \((n'(x),p(x))\in L\),
that \(n'(x)\) preserves \(T\) under conjugation, and that
\[
   \beta(x)=n'(x)n(x)^{-1}\in T.
\]
The function \(\beta\circ\sigma\) is continuous. The root-vector
comparison of p. 83 enters as
\(\alpha(\beta(\sigma(w)))^2=1\) for \(\alpha\in R\). The corresponding
hypothesis on the Weyl generators is \(\beta(s)^2=1\) for \(s\in S\).
These sign hypotheses and the normalizer data are inputs to this
calculation. Constructing them from compatible splittings is separate.

## Conclusion

There is one continuous central cocycle \(z\) in the sense of
`Langlands.Endoscopy.Data.IsCocycle`, with
\[
  z(p(x))=\beta(x)^{-2},\qquad
  z(p(x))\beta(x)c^{-1}=(\beta(x)c)^{-1}\quad(c\in T).
\]
In particular the correction is independent of the choice of \(x\)
over \(w\). With \(x=\kappa'(w)\), \(b(w)=\beta(x)\), and \(c=r'r^{-1}\)
as on pp. 80–81, the second equality is the inversion of \(a=bc\) when
the character data replace \(c\) by \(c^{-1}\). The cocycle gives a
continuous group automorphism of \(L\) by
\((g,w)\mapsto(z(w)g,w)\). It is the identity on the dual group.
Composing the original embedding with this automorphism gives the
corrected embedding in the convention of p. 84. The auxiliary isomorphism
in the opposite direction uses its inverse as on p. 79.

The calculation uses neither stabilization nor global induction.
It does not evaluate the local Langlands pairing or assert inversion
of the remaining transfer factors.
