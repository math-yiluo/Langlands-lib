# Tangent points of a split torus in character coordinates

`Langlands.Ngo.toralTangent` proves `ToralTangentStatement`. Let $T$ be a
split torus over a field $k$, let $X$ be its full character lattice and let
$A$ be any commutative $k$-algebra in the same universe. Write
$D_A=A[\varepsilon]/(\varepsilon^2)$. The bijection

$$
\ker\bigl(T(D_A)\to T(A)\bigr)
  \simeq \operatorname{Hom}_{k\text{-alg}}
     \bigl(\operatorname{Sym}_k(k\otimes_{\mathbb Z}X), A\bigr)
$$

sends $\xi$ to the map taking `toralLinear k χ` to the coefficient of
$\varepsilon$ in $\chi(\xi)$. It commutes with every change of test algebra.

## Proof

The character evaluation `SplitCharacterPoint.value` agrees by definition
with `Lie.characterValue`. By `value_affineMap`, taking the constant term
of a character value evaluates the character on the reduction. Since a
character preserves the identity, the value on $\xi$ is of the form
$1+\varepsilon d_\xi(\chi)$. Multiplication of two such units adds the two
coefficients. Thus `coefficients` gives a $\mathbb Z$-linear map
$d_\xi:X\to A$.

`coefficients_bijective` uses the splitting in both directions. Equal
coefficients give equal character values, and `ext_of_isSplitTorus`
then gives equality of the original points. Conversely, given a
$\mathbb Z$-linear $d:X\to A$, `splitTorus.infinitesimalUnitAddHom`
gives the multiplicative assignment $\chi\mapsto 1+\varepsilon d(\chi)$.
`AddMonoidAlgebra.lift` extends this assignment to $k[X]\to D_A$.
Changing coefficients along this map in `SplitCharacterPoint.universalPoint`
produces a point $s\in T(D_A)$ with the prescribed values by
`value_universalPoint`. Every character takes value one on its reduction,
so the same separation theorem over $A$ gives $s\bmod\varepsilon=1$.
Taking second coefficients recovers $d$.

The proof composes this bijection with `LinearMap.liftBaseChangeEquiv`
and `SymmetricAlgebra.lift`. Evaluating the two lifts on the generator
associated to $1\otimes\chi$ gives $d_\xi(\chi)$, as required by
`IsToralTangent`. For $f:A\to B$, `lieKernelMap_val` describes change of
coefficients by applying $f$ to both components of the dual number.
`value_affineMap` therefore gives the same second coefficient as
postcomposing the algebra map with $f$. `IsToralTangent.unique` gives the
equality of algebra maps.

## Relation to the toral quotient

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §1.1, pp. 8–9, uses the coordinate algebra of the Lie
algebra of the split maximal torus. Section 1.10, p. 20, uses the
differentials of roots in this algebra. The argument above derives the
character coordinates from the split torus itself and works in every
characteristic. The published PDF `Published - IHES 111 (2010).pdf` has
literature ID `ngo-2010-fundamental-lemma-published` and SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
