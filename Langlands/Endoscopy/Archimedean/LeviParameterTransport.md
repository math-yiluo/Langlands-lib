# Transport on the complexified split dual of a twisted Levi

In the Weyl action of MW IV.1.4, p. 433, a change of Levi transports the twisting parameter contragrediently to its action on split directions. MW IV.1.1, pp. 424–425 supplies the convention of invariant quadratic forms and Hermitian complexifications. The linear algebra here applies over any ground field for the group schemes. The cocharacter spaces always have real scalars.

`SplitChart A n` chooses a twisted split center and real linear coordinates on its cocharacter space. In coordinates the Euclidean pairing identifies the real space with its dual. Fix charts $C,E$ on $A,B$ respectively and a rational transporter coset $s\in W(A,B)$. For the map $p$ on cocharacters specified by `MW.LeviSpace.ParameterMap`, `Orthogonal` requires
$$
\|E(p x)\|=\|C(x)\|.
$$
`Induces` requires a complex linear isometric equivalence $u$ to take $C(x)$ to $E(p x)$ on the real form. Both predicates are used on transporter cosets, where `ParameterMap.exists_unique` supplies the map $p$ and its uniqueness.

`LeviParameterTransportStatement` asserts existence and uniqueness of $u$ under the norm condition. The map commutes with real projection and satisfies
$$
\operatorname{eval}_E(u z,p x)=\operatorname{eval}_C(z,x),
\qquad \operatorname{eval}_C(z,x)=\sum_i z_i C(x)_i.
$$
This is the inverse dual law. The identity coset on $A$ induces the identity and a second transport by $t$ inducing $v$ gives $v\circ u$ for $t s$. These rules follow by complexifying the real maps of `MW.LeviSpace.ParameterMap` and using their identity and composition laws.
