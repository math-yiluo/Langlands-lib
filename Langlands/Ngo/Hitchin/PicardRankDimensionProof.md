# Computing the abelian dimension of a Picard presentation

`picardRankDimension` proves `PicardRankDimensionStatement`. The
calculation starts with unframed affine rank \(\delta\) and keeps the
relative dimension \(r\) of the given smooth affine homomorphism
\(F\to P\) to a model of the sheaf of classes. Thus the dimension
available for the unframed ranks in the comparison of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §4.9.3 (pp. 69–70), is \(d-r\)
when the presenting group \(F\) has dimension \(d\).

Choose a witness for `HasPicardAffineRank` and write \(a\) for its
abelian rank. `UnframedPicardRepresentation.transfer_ranks` transfers
its ranks \((a,\delta)\) to the specified model \(P\). For every pair
\((b,t)\) of Chevalley ranks of \(F\), `framingRank` gives \(b=a\)
and \(t=r+\delta\). Since \(F\) is smooth, `exists_chevalleyRanks`
supplies such a pair. Substitution proves the converse implication.

Choose a representative of the identity component of \(F\). Its open
immersion into \(F\) gives it relative dimension \(d\) over the field.
By `GeometricChevalley.on_component`, the ranks just computed give
relative dimension \((r+\delta)+a\) on this same component. It is
connected and nonempty, so `RelativeRoot.relativeDimension_eq` equates
the two values. Rearrangement gives \(a+\delta+r=d\).
