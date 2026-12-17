# Integral sections and components of the special fibre

Let $R$ be a Henselian local ring with a surjection onto an algebraically closed field $K$. Let $G$ be a smooth affine group scheme over $R$ and $i:H\to G$ its relative identity component. Write $S=G_K$. The homomorphism `reductionComponent` is the composite of reduction of sections and projection to `RationalComponentQuotient S`, the quotient of $S(K)$ by the points of the identity component.

`HenselianComponentsStatement` gives the following assertions.

* Reduction $G(R)\to S(K)$ is surjective.
* The quotient of $S(K)$ is finite and its natural embedding into the connected components of the scheme $S$ is bijective.
* The map `reductionComponent` is surjective and its kernel is the image of $H(R)$ in $G(R)$.
* For any field $F$ over $R$ for which $G_F$ is connected, $i_F$ is an isomorphism.

The scoped instances in `HenselianComponents` express preservation of smoothness and affineness under field base change. This result isolates the reduction argument for the finite group in Ngô, §3.9.1. The closed point of a local scheme detects factorization of a section through an open subgroup, and smooth lifting gives surjectivity.
