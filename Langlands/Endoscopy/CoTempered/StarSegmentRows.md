# Segment rows from the two endpoint charts

`StarSegmentRowsStatement` gives `TableJacquetData.HeadRows` for a segment Δ of length ℓ and cuspidal rank m. The full head and the two singleton heads must be realized on the indicated models. The singleton at the base uses the pullback of the second table factor by the given automorphism. The statement assumes `SupportGeometry` and `StarSegmentRows.Positions`.

The positions specify an extension of each input group, the two distinguished double cosets, the possible exchange orbit and the cuts at all other positions. They include induction topology and finiteness hypotheses. The coordinate conditions `Chart` apply uniformly to segments of the indicated rank and length. In the ordinary chart the extracted block is the last member. In the reflected chart the first member is extracted and the factors exchange places. At length one `PointChart` applies to the entire linear factor.

At a proper split, `End` compares the residual induction of each irreducible linear model with induction from the table and requires admissibility and finite length there. At length one it instead requires a residual line whose induction realizes the input label. The two `TestFor` conditions specify which conclusions are retained. Each side can keep its specified remaining head, keep an unchanged input at length one, or retain just admissibility and finite length.

This is an internal reduction for the two deletions in AGIKMS §7.5, pp. 131–132, and the segment calculation of Theorem C.4.4(1), pp. 175–176. The existence of the orbit data and residual comparisons is a hypothesis.
