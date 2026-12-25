# Descent of the two sets of fixed sections to the base field

`Langlands.Ngo.Counting.completedSections` proves `CompletedSectionsStatement` by comparing the two fixed sets with the same rational points.

For an extension $E/F$, the projection of the coefficient test to the base test is an epimorphism in the slice. Indeed the underlying morphism of schemes is an effective epimorphism. Thus two rational sections agreeing over $E$ are equal. For a family of automorphisms with joint fixed field $F$, apply `fixedCoefficientDescent` to a fixed section over $E$. Convert the descended ring point to a section over the identity test by `rationalPointEquiv`. The underlying scheme map is unchanged by this conversion.

First take all the automorphisms of $K/F$, using the fixed field theorem for arbitrary Galois extensions. Next take the singleton family consisting of the completed Frobenius on $L$. Here `completedPoints` gives the Frobenius lift condition and `completedFixed` computes the fixed field. Composing the inverse of the first bijection with the second gives the required equivalence. Its values on extended sections determine it by surjectivity of the first bijection.

Finally the coefficient point of an extended rational group element is its pullback along the projection. Naturality of the action and cancellation of the projection reduce both transport equations to the same equation over $F$.
