# Field extension of homogeneous toral generators

`Langlands.Ngo.DeltaCodimension.generatorExtension` proves
[`GeneratorExtensionStatement`](GeneratorExtension.md). Fix a field map
$\varphi:K\to\Omega$ and a presentation $F$ of the Weyl invariants on the
split torus Lie algebra. Write $A_K$ for the toral algebra, $A_K^W$ for
its invariant subalgebra and $\varphi_*$ for the coefficient map on
polynomials.

## Coordinates on the toral algebra

`map_presentation` compares two ring homomorphisms out of a polynomial
ring. Given presentations $e$ over $K$ and $f$ over $\Omega$ and a map $m$
between the presented algebras, it suffices to check $f\circ\varphi_*=m\circ e$
on constants and on the variables, by `MvPolynomial.ringHom_ext`.

For any integral basis $B$, apply this to the inverses of `toralCoordinates`
and to `toralScalarMap`. The constant identity is `toralScalarMap_algebraMap`.
The inverse coordinate maps send the $i$th variable to the linear function
attached to $B_i$, which `toralScalarMap_linear` carries to the same linear
function over $\Omega$. Applying the resulting identity to the coordinates
of $x\in A_K$ gives `toralCoordinates_scalarMap`. Thus extending $x$ acts
on its coordinates by $\varphi_*$.

## The extended presentation

Give $\Omega$ its $K$-algebra structure via $\varphi$. Since $\Omega$ is
flat over $K$ and $W$ is finite, the invariant part of
[`toralScalarExtension`](../ToralScalarExtensionProof.md) gives the last
isomorphism in the composite

$$
 \Omega[T] \xrightarrow{\sim} \Omega\otimes_K K[T]
 \xrightarrow{1\otimes F} \Omega\otimes_K A_K^W
 \xrightarrow{\sim} A_\Omega^W.
$$

The first map is the inverse of `MvPolynomial.algebraTensorAlgEquiv`.
It sends $T_i$ to $1\otimes T_i$, so the composite sends $T_i$ to
`invariantScalarMap` applied to $F(T_i)$. The coordinate formula above
therefore proves compatibility in every integral basis. By
`MvPolynomial.IsHomogeneous.map` each resulting polynomial is homogeneous
of the original degree. We use the degree function and its positivity
proof from $F$ unchanged.

## An arbitrary compatible presentation

For any compatible $G$, take the basis `Module.finBasis ℤ X`. Compatibility
and `toralCoordinates_scalarMap` give identical coordinates for $G(T_i)$
and the extension of $F(T_i)$. Injectivity of the coordinate equivalence
and of the invariant inclusion gives equality in $A_\Omega^W$. On constants
the scalar formula restricts to the invariant subalgebras. Applying
`map_presentation` again gives
$G(\varphi_*p)=\mathrm{invariantScalarMap}(F(p))$ for every $p\in K[T]$.
