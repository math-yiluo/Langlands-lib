# Casselman–Wallach extension for real general linear groups

`Langlands.Archimedean.realSmoothCasselmanWallachExtension` proves `RealSmoothCasselmanWallachExtensionStatement.{uV, uE₁, uE₂}` with the three independent carrier universes and the actual Banach actions of `GL_(r+1)(ℝ)`. [Extension statement](SmoothCasselmanWallachStatement.md)

The Lean proof applies `realSmoothCasselmanWallachExtension_of_bound` to `realSmoothCasselmanWallachBound`. The bound controls the underlying target Banach norm by finitely many genuine source word seminorms. Applying it to the algebraic derivatives of each vector and using the two intertwining identities gives continuity of `f ∘ e⁻¹` on the compact-finite source subspace for the genuine word-derivative topologies. [Word-seminorm bound proof](../../Global/RankinSelberg/RealSmoothCasselmanWallachBoundProof.md)

The reduction extends this map from the dense compact-finite subspace to the complete target smooth carrier. The extension `T` satisfies `T(e v) = f v` for every `v`, with `e v` viewed in the full source smooth carrier. By continuity and density, `T` commutes with the orthogonal group action and with the genuine derived operators on the whole source. The real group intertwining theorem then gives equivariance for every element of `GL_(r+1)(ℝ)`. [Proof of the reduction](SmoothCasselmanWallachBound.md#the-reduction)
