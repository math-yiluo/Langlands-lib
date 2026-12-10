# Composition of pullback comparisons and their conjugates

`CategoryTheory.PullbackFamily.AdjointData` pairs the pullbacks of a `PullbackFamily.Data` with adjoint pushforwards. Its compatibility field says that the mate of the pullback composition isomorphism is the inverse of the pushforward composition isomorphism. The pushforward family is indexed by the opposite of the base category.

`PullbackFamily.Comparison.conjugate` takes mates using the pullback–pushforward adjunctions and adjunctions for the functors being compared. In `respectsComposition_of_conjugate`, the pullback equation is expressed as an equality of natural transformations. Conjugation is injective and reverses vertical composition, exchanges the two whiskerings, and sends the associators to the corresponding associators of the right adjoints. After applying these formulas, the pushforward composition equation implies the conjugated equation by cancellation of the pushforward composition isomorphisms.
