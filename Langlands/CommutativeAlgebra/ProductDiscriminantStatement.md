# Trace discriminants and finite products

`Langlands.CommutativeAlgebra.ProductDiscriminantStatement` states the
multiplicativity of the trace discriminant for a finite product of commutative
algebras over a commutative ring $R$. For a finite basis $b_i$ of each $A_i$,
`Pi.basis b` is indexed by pairs consisting of a factor and a basis index in
that factor. Its vectors are supported in just that factor. Then

$$\operatorname{disc}_R(\operatorname{Pi.basis}(b)) =
\prod_i \operatorname{disc}_R(b_i).$$

This is the linear algebra step used to add the contributions of the branches
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.6, pp. 45–46.
The identity itself requires neither a domain hypothesis nor a separability
hypothesis.
