# Irreducibility by restriction to the Weil group

`lisseRealization` proves `LisseRealizationStatement` for a smooth
irreducible affine of finite type over a finite field, with $\ell$
distinct from its characteristic. The conclusion concerns subobjects
that are lisse and carry the Weil action. This is the irreducibility
needed to apply the local system argument of Beilinson–Bernstein–Deligne,
*Faisceaux pervers*, Corollary 5.3.4, p. 136, to Weil realizations.

## The geometrically connected case

Choose a rational point of the geometric fibre over the algebraic
closure and a lift of Frobenius. Smoothness gives regularity on both
the scheme and the geometric fibre. The monodromy equivalence on the
scheme identifies irreducibility of the adic local system with
irreducibility of its arithmetic fundamental group representation $\rho$.

Restriction along `FrobeniusBasePoint.arithHom` preserves this
irreducibility. Indeed, let $U$ be a Weil-invariant subspace and take
$v\in U$. For every linear form $\varphi$ annihilating $U$, the matrix
coefficient $g\mapsto\varphi(\rho(g)v)$ is continuous and vanishes on
the dense image of the Weil group by invariance. It therefore vanishes
everywhere. The double annihilator criterion gives $\rho(g)v\in U$
for every $g$, so arithmetic irreducibility forces $U$ to be zero or
the entire stalk.

`pullbackStalkEquiv_fundamentalRep` identifies this restriction with
the Weil fundamental representation, using the canonical Frobenius
structure of the pullback. The monodromy equivalence on the geometric
fibre then gives irreducibility among lisse Weil sheaves.

## Passage to the field of constants

`exists_constantField_of_smooth` factors the structure map through a
finite field extension over which the same scheme is smooth and
geometrically connected. The functor `constantFieldFunctor` takes the
first component of the geometric fibre. The comparison for constant
twists at scalar one identifies the image of the original realization
with the realization over this larger field.

The functor preserves lissity by pullback and preserves monomorphisms
by the equivalence on ambient Weil sheaves. The image of the realization
is nonzero, so the realization is nonzero. For a lisse subobject, either
its image is zero or the transported inclusion is invertible. Faithfulness
and preservation of zero morphisms reflect the zero identity in the first
case. Full faithfulness reflects invertibility in the second. This proves
irreducibility with the original Frobenius action.
