# Compact Cartans with a regular direction

`VoganLieResolution.CompactFlag` collects a split Cartan of the complexified compact Lie algebra, an adjoint weight basis, stability under compact conjugation and a real-regular element negated by that conjugation. These are internal data for the choice of positive roots in the grading estimate.

`exists_compactFlag` first puts any specified commuting family of real compact elements in a real compact Cartan. Its complexification is again Cartan, and `splitCartanOfReductive` applies by reductivity of the complexified compact algebra. This gives the weight basis. Compact conjugation agrees with minus the ambient adjoint on this algebra, as one checks on real compact generators. Thus stability under the adjoint gives stability under conjugation.

`VoganThetaParabolic.exists_regular_direction` supplies a self-adjoint element where the real parts of all nonzero weights are nonzero. Every function with a nonzero simultaneous eigenvector is a linear form by `weightForm`, so this gives `IsRealRegular` for the adjoint action. Self-adjointness gives the required conjugation sign. Taking the specified family empty proves unconditional existence.
