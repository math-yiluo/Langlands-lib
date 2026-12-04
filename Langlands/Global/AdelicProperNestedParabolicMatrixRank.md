# Matrix rank for a proper parabolic in a standard Levi

`StandardParabolicFamily.positive_matrixRank_of_proper_nestedParabolic` shows that a closed matrix realization of the ambient group has positive size whenever a standard parabolic index `I` is strictly below another index `J`.

The proof is by contradiction in size zero. The Library result `StandardParabolicFamily.standardIndex_eq_top_of_rank_zero` in `Langlands.Global.AdelicWeakOrthogonalityRankZero` shows that a closed representation into zero-dimensional invertible matrices forces every standard parabolic index to be the full index. Applied to `I` and `J`, it gives `I = J`, which contradicts the strict inequality `I < J`.
