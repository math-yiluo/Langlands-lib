# Affine tests over the spectrum of a ring

This module shows that, over $\operatorname{Spec}\Omega$ for a commutative ring
$\Omega$, a morphism out of a scheme is determined by its values on affine
tests, and that a family of morphisms on affine tests which is natural in the
test glues to a morphism. Two standard facts give this: every scheme is covered
by affine opens, and representable functors are sheaves for the Zariski
topology. All declarations are in the namespace
`Langlands.Ngo.Hitchin.AffineTest`.

## Affine tests

For an $\Omega$-algebra $A$ (an object of `CommAlgCat Ω`), `spec A` is the
scheme $\operatorname{Spec}A$ over $\operatorname{Spec}\Omega$, that is
`(algSpec (CommRingCat.of Ω)).obj (op A)`.

* `exists_iso_mk`: for a ring $R$ and any morphism
  $g:\operatorname{Spec}R\to\operatorname{Spec}\Omega$, there is an
  $\Omega$-algebra $A$ with `spec A` isomorphic to $(\operatorname{Spec}R, g)$
  over $\operatorname{Spec}\Omega$. One takes $A=R$ with the algebra structure
  given by the ring map $\Omega\to R$ that induces $g$ (`Spec.preimage g`). The
  isomorphism is the identity of $\operatorname{Spec}R$.
* `exists_iso_of_isAffine`: every scheme $T$ over $\operatorname{Spec}\Omega$
  whose underlying scheme is affine is isomorphic over $\operatorname{Spec}\Omega$
  to some `spec A`. Apply `exists_iso_mk` to $\Gamma(T,\top)$ and the
  isomorphism $T\cong\operatorname{Spec}\Gamma(T,\top)$.

## The covering sieve

`presieve T` consists of the morphisms $Z\to T$ over $\operatorname{Spec}\Omega$
whose source is isomorphic over $\operatorname{Spec}\Omega$ to some `spec A`.
`generate_presieve_mem` proves that the sieve it generates belongs to the Zariski
topology on schemes over $\operatorname{Spec}\Omega$
(`Scheme.zariskiTopology.over (Spec (.of Ω))`). The affine open cover of $T$
generates a Zariski covering sieve. Each member
$\operatorname{Spec}R_i\to T$ of that cover lies in `presieve T` by
`exists_iso_mk`, so the generated sieve is larger and therefore covering.

The over-topology of the Zariski topology is subcanonical. So
`isSheafFor` shows that the functor of points `yoneda.obj W` of any scheme $W$
over $\operatorname{Spec}\Omega$ satisfies the sheaf condition for `presieve T`.

## Extension and gluing

* `hom_ext`: two morphisms $f_1,f_2:T\to W$ over $\operatorname{Spec}\Omega$
  are equal if $g\circ f_1=g\circ f_2$ for every $\Omega$-algebra $A$ and every
  $g:$ `spec A` $\to T$. This is the separatedness part of `isSheafFor`.
* `exists_glue`: let $s_A$ send each morphism $h:$ `spec A` $\to T$ to a morphism
  `spec A` $\to W$. Suppose $s_{A'}(g\circ h)=g\circ s_A(h)$ for every morphism
  $g:$ `spec A'` $\to$ `spec A` over $\operatorname{Spec}\Omega$. Then there is a
  morphism $f:T\to W$ with $h\circ f=s_A(h)$ for all $A$ and $h$.

  The proof defines a family of elements on `presieve T` by transporting $s$
  along the chosen isomorphisms with affine tests. The naturality hypothesis
  shows that the transport does not depend on the isomorphism. For two members
  $Z_1\to T$ and $Z_2\to T$ and morphisms from an arbitrary $Z$ that agree in
  $T$, compatibility is an equality of morphisms out of $Z$. By `hom_ext` this
  only has to be checked after composing with affine tests $\operatorname{Spec}A\to Z$, where it
  follows from naturality. The amalgamation given by `isSheafFor` is $f$.

Only naturality along morphisms between affine tests is assumed. Fibre
products of affine tests over $T$ need not be affine, and `hom_ext` is what
avoids them.
