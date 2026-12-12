# Reduction of the segment-head classification

`Langlands.AllFieldBZ.SegmentHeadSquareIntegrableReductionStatement` is an internal implication between Library statements. All the field packages and representation spaces in the two hypotheses are in universe zero, as required for `SegmentHeadSquareIntegrableStatement`.

Assume `Classification.InductionEndpointCriterionStatement` and `Classification.OrderedSpecialEmbeddingStatement` for every such field package and topological datum. The conclusion comprises the five assertions of `SegmentHeadSquareIntegrableStatement` over every nonarchimedean local field in `Type`. They identify the irreducible essentially square-integrable representations of positive rank with segment heads, give the central character on roots of unity and assert uniqueness up to equivalence and existence of a head for each segment.

The reason for this formulation is the opposing order of the two endpoint inequalities in any ordered embedding with more than one factor. For the other direction the Jacquet factors of a head come from consecutive subsegments in decreasing order, giving the strict inequality in the criterion. This reduction of the classification in Zelevinsky (1980), §9.1–9.3, separates its analytic and ordering hypotheses from the consequences of the segment Jacquet formulas.
