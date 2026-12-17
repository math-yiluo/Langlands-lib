# The rational Kummer class with its Tate twist

Ngô uses cup product with a hyperplane class in the proof of Proposition 7.5.1
(§7.5, printed p. 122). `Langlands.Geometry.RationalChernStatement` records
two properties of the first Chern class needed to use this construction with
algebraic ℓ-adic coefficients. It is an auxiliary statement derived from the
pro-étale Kummer construction.

Let ℓ be prime. For a scheme $X$, assume short exactness of the specific
pro-étale sequence `ProEtaleKummer.sequence X ℓ`. Apply the exact free module
functor for the condensed algebraic closure of $\mathbf Q_\ell$ to the
integral class `ProEtaleChern.chern` of $L\in\operatorname{Pic}(X)$.
The coefficient map `KummerTate.rational` takes the free module on compatible
roots of unity to the first Tate twist. The inverse left unitor writes this
as the first tensor power in the Tate twist convention. Postcomposing in
degree two gives `RationalChern.chern`, with target
`(tateTwistDerived X ℓ 1)⟦(2 : ℤ)⟧`. Its source is the degree-zero complex of
the free module on the constant integer sheaf.

The first assertion says that tensor product of line bundles gives addition
of these arrows. For the second, let $g:X\to Y$ be a morphism with $Y$ over
a field in which ℓ is nonzero. Assume short exactness on both schemes.
After applying the canonical pullback isomorphism of Tate twists to the
target, the pullback of the class on $Y$ equals the class of $g^*L$ on $X$
precomposed with `pullSource`. This source comparison uses the free module
pullback isomorphism followed by the map of constant integer sheaves.
