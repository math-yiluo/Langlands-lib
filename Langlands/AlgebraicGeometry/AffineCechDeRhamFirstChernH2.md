# The first Chern class in degree-two relative de Rham cohomology

Let \(R\) be a commutative ring and \(f : X \to \operatorname{Spec} R\) a
smooth separated morphism. Fix a finite affine open cover \(U\) and a
frame of the line bundle on each chart. `AffineCechDeRhamFirstChern`
defines the transition unit \(g_{ij}\) by \(e_j=g_{ij}e_i\) on the
overlap. Its cocycle has overlap components \(g_{ij}^{-1}dg_{ij}\)
and zero function and chart two-form components.

`firstChernClass` takes the class of this cocycle in the degree-two
quotient `H2 f U`. Changing the frames on \(U\) changes the cocycle
by a total boundary and preserves its class.

Lan uses the first Chern class of the Poincaré line bundle in the
construction of the de Rham polarization pairing. [*Arithmetic
compactifications of PEL-type Shimura varieties*, revision of 14 March
2021, §2.2.4, p. 156](https://www.kwlan.org/articles/cpt-PEL-type-thesis-revision.pdf#page=184)
