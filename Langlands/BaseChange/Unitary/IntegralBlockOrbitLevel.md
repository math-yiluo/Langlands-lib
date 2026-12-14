# Integral sections in matrix coordinates

Let $R\to S$ be injective. For a similitude group with adjoint-stable matrix support over $R$ and finite free coefficient algebras $E_w$, `AdjointPattern.affine_extends_iff` tests whether an affine $S$-point extends to an $R$-section. Each entry must come from $E_w$ in $S\otimes_R E_w$, and the multiplier must come from a unit of $R$.

`liftEntries` chooses entry lifts. The support condition descends because each coefficient algebra is flat and hence embeds in its scalar extension. The tensor unit isomorphism identifies the original matrix with its tensor by one. The entry formula for `piBaseChangeEquiv` therefore identifies the image of coefficient change with the entrywise condition in `lift_iff`. Naturality of the affine comparison and the lifting criterion of `SimilitudeLift` give the assertion for similitudes.

For an integral block orbit over $A$, apply the result to $S=R\otimes_A k$. The embedding $A\to k$ stays injective after tensoring with the free multiplier algebra $R$. The section comparison for Weil restriction gives `IntegralBlockOrbit.extends_entries` over $A$.
