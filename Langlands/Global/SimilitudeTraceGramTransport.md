# Trace Gram determinants of transported similitude Lie lattices

`traceGramMatrix` evaluates the regular trace pairing
\((x,y)\mapsto \operatorname{Tr}_{B/\mathbf Q}(xy)\) on a family in
the rational algebra \(B\). Its determinant on a finite family is
`traceGramDet`.

Suppose two finite rationally independent families have completed
integral spans carried to one another by a finite adelic algebra
equivalence. The base-changed family in each span is linearly
independent. The proof uses the basis of its rational span and
flatness to preserve the injection of that span after scalar extension.
Expressing each transported basis vector in the other family gives
integral coefficient matrices in both directions. Their linear maps
on the coefficient spaces are inverse by independence. Their ranks
are therefore equal, and the proof reindexes one family to compare
the square Gram matrices.

The regular trace commutes with scalar extension and is invariant
under algebra equivalences, since they conjugate the maps of left
multiplication. Bilinearity then gives integral matrix congruence of
the scalar-extended Gram matrices. The
[absolute determinant comparison](FiniteAdelicGramDeterminant.md)
gives equality over \(\mathbf Q\).

For the congruence Lie lattices of two involutions, integral bases
are rationally independent and generate their respective completed
spans over \(\widehat{\mathbf Z}\). The
[Lie-lattice transport](SimilitudeLieLatticeTransport.md) supplies
the completed span comparison for a full integral order transported
by an equivalence intertwining the extended involutions. Thus any
integral bases at a positive congruence level give the same absolute
trace Gram determinant. This derived discriminant identity supplies a
finite congruence-volume comparison in the trace-form normalization
of the geometric comparison of Kottwitz (1992), §4.
