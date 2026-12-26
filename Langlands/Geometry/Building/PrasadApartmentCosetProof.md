# Correcting an apartment transporter by a torus element

`prasadApartmentCoset` proves `PrasadApartmentCosetStatement` by applying
`unramifiedSubgroupCoset` to the centralizer over the ground field.
Represent the centralizer of $T$ by a closed immersion $j:H\to G$.
By the equality of centralizer functors and compatibility with base change,
$H_K$ identifies over $G_K$ with the centralizer in the building data.
Quasi-splitness over $K$ makes this a torus.

Apply `unramifiedTorusIwahoriModel` to this torus. Its smooth model has
geometrically connected fibres. The whole-apartment zero-fixer formula,
transport of the centralizer filtration along the representing isomorphism,
and the torus filtration at zero identify the image of its integral points
under $j_K$ with $G(K)^0\cap\operatorname{Fix}(A)$.

The zero subgroup is Galois stable. The semilinear apartment maps are
surjective, and equivariance of the action then gives stability of the
pointwise fixer. Since $j$ is defined over $F$ and $j_K$ is a monomorphism,
stability of the image implies stability of the integral subgroup itself.
The subgroup coset theorem now gives the right correction and a rational
representative.
