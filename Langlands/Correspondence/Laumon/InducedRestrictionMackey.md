# Mackey decomposition for finite-index induction

`Langlands.Henniart.Laumon.restrictInduceEquiv` identifies the restriction along
`ιD : D →* G` of a representation induced along `ιH : H →* G` with a finite
direct sum of representations of `D`. The map `ιH` is injective with
finite-index image. The index type is a finite system of representatives
`s t` of the double cosets `ιD(D) s t ιH(H)`. The summand at `t` is induced
from the subgroup of elements `d` for which `(s t)⁻¹ * ιD d * s t` belongs to
`ιH(H)`. Its coefficient representation is obtained by restricting along
the homomorphism that sends `d` to the preimage of that conjugate.

The construction follows the double-coset decomposition in Serre,
*Linear Representations of Finite Groups*, §7.3, Proposition 22,
printed pp. 58–59. It uses the left-equivariant function model of induction,
with right translation. The subgroup in this version is the preimage under
`ιD` of the intersection of `ιD(D)` with the conjugate of `ιH(H)`. The
construction works with arbitrary `ιD` and with separate universes for the
coefficient field, groups, representation space, and index type.

In the function model, the component at `t` evaluates a function `φ` at
`(s t)⁻¹ * ιD d`. Inverting the given double-coset factorization expresses
every element of `G` as `ιH h * (s t)⁻¹ * ιD d` for a unique `t`. A family of
component functions extends to that element by acting by `h` on the
`t`-component evaluated at `d`. The equivariance condition on the component
gives independence of the factors `h` and `d`. Right translation by `ιD g`
corresponds to right translation by `g` in each component, and the finite
product of the component spaces is identified with their direct sum.
