# Centralizer of a singular product element

`sl2Product` proves `SL2ProductStatement`. The calculation supplies an example for the distinction between central and singular elliptic terms in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §9.6.

Over a commutative ring write the quadratic unit as $z=a+b\eta$, where $\eta^2=d$ and $b$ is a unit. The top row of the equation

$$g\begin{pmatrix}a&b\\db&a\end{pmatrix}=\begin{pmatrix}a&b\\db&a\end{pmatrix}g$$

gives $g_{10}=dg_{01}$ and $g_{11}=g_{00}$ by cancellation of $b$. Thus $g$ is the matrix of $g_{00}+g_{01}\eta$. Its determinant is the quadratic norm, so this element has norm one and is a unit. The embedding is injective. Its image is commutative, and the second factor of a pair commutes with the identity without restriction. This proves existence and uniqueness in the ring assertion.

For any test scheme over the field, the section pulls back to the same matrix with coefficients mapped to the global functions of the test. The image of $b$ is still a unit. The point equivalences for the norm kernel and the special linear group therefore identify the range of `schemeEmbed` with the point centralizer. `represents_product` uses the two product projections to preserve monicity and to identify the product range with the centralizer of the section paired with the identity. This works for arbitrary tests, including nonreduced ones.

The lower unitriangular matrix with lower entry one violates the required bottom row condition. This proves noncentrality in the ambient group. The matching element is central in the product of the norm kernel with the second special linear group. If this product were a torus, its rational points would commute. Lifting arbitrary special linear matrices through the second factor would force them all to commute, contradicting the same lower unitriangular example.
