# Tangents of a quotient of positive loop groups

Let $G\to H$ be a homomorphism of affine group schemes over $R=K[[t]]$,
where $K$ is a field. Suppose a natural homomorphism from the positive
loops of $H$ to the points of a finite type affine $K$-group $Q$ has the
following properties over $D=K[\epsilon]/(\epsilon^2)$.

* Its kernel on $D$ is the image of $G(D[[t]])$.
* Every tangent vector of $Q$ at the identity lifts to $H(D[[t]])$.

`Differential.lieColength_eq` identifies the length of the cokernel of the
map on Lie algebras over $R$ with the dimension of the Lie algebra of $Q$
over $K$. This is an auxiliary calculation for the change of integral model
in `PicardKernelStatement`.

The proof interchanges series and dual numbers by the $R$-algebra
isomorphism $R[\epsilon]/(\epsilon^2)\simeq D[[t]]$, checked on coefficients.
The isomorphism respects rescaling of $\epsilon$ by any element of $K$.
Naturality therefore gives a group map on dual-number points respecting
these rescalings. At scalar zero this means compatibility with the
operation of taking the reduction and lifting it back as a constant point.
Consequently the map restricts to the identity kernels and gives a
$K$-linear map on Lie algebras.

Dividing any lift of a tangent vector by the constant lift of its reduction
makes it a tangent vector with the same image. The same normalization in
$G$ turns a preimage of a kernel element into a preimage in the Lie algebra
of $G$. This proves surjectivity and exactness respectively. The first
isomorphism theorem identifies the cokernel, after restriction of scalars,
with the Lie algebra of $Q$. Finally `powerSeries_length_eq` equates length
over $R$ with length over $K$, and the latter equals the finite dimension.
