# Specialization of invariant differential bases

`toralInvariantFormsBaseChange` proves `ToralInvariantFormsBaseChangeStatement`
by applying `toralInvariantFormsBaseChange_of` to `toralPolynomiality`,
`weylOrderUnit` and `toralInvariantForms_basis`. For a finite reduced based
root datum on finite free lattices over a field with `GoodCharacteristic k b`,
the first gives existence of a homogeneous generating system. The proof of
the remaining claims works for every such system $F$.

Write $V=k\otimes_{\mathbb Z} X$, $S=\operatorname{Sym}_k V$ and $C=S^W$.
For any commutative $k$-algebra $B$, equip it with the $C$-algebra
structure given by a $k$-algebra map $a:C\to B$. Compatibility with the
ground field gives the scalar tower
$k\to C\to B$. Reassociation gives a $B$-linear equivalence
$$B\otimes_C(S\otimes_k V)\simeq (B\otimes_C S)\otimes_k V.$$
It intertwines the actions on $r\otimes(f\otimes v)$ by construction,
and on $r\otimes\omega$ by tensor induction on $\omega$. The Weyl group
is finite and its order is a unit in $k$, hence in $C$. Applying
`Langlands.LinearAlgebra.invariantsBaseChange` to this equivalence gives
`toralInvariantFormsAt_equiv`. It sends $1\otimes\omega$ for invariant
$\omega$ to `toralSpecializeForm` applied to its underlying form. Thus the
scalar extension of the invariant basis maps to a basis whose underlying
vectors are exactly `F.differentialAt a i`. Averaging in the
[base change theorem](../LinearAlgebra/InvariantsBaseChangeProof.md)
allows arbitrary $B$, including nonflat $C$-algebras.

For the coefficient identity, `toralSpecializeForm_repr` reduces to pure
tensors by additivity. The coordinate of $f\otimes v$ is the corresponding
scalar coordinate of $v$ times $f$. Moving that scalar through the tensor
product gives the right inclusion of this coefficient. The gradient identity
from `toralDifferential_spec` then gives each entry of the specialized
matrix. For any $B$-algebra $D$ with compatible $k$-structure and any
$k$-algebra map $x:S\to D$ extending $a$ through $B$, `toralLiftEval_tmul`
evaluates $1\otimes f$ to $x(f)$. The evaluated matrix therefore agrees
entry by entry with the gradient matrix mapped along the coordinate lift. Since an
algebra homomorphism preserves determinants, its determinant is the image
of `F.jacobian L` as asserted. Explicitly, with $q$ the inverse of
`toralCoordinates k L` and $y=x\circ q$, the matrix $M$ of the specialized
forms satisfies
$$
  \operatorname{ev}_x(M_{ij})=y(\partial_j F_i),\qquad
  \det(\operatorname{ev}_x M)=y(F.\mathrm{jacobian}\ L),
$$
where $F_i$ denotes `F.polynomial L i`. No invertibility of the evaluated
determinant is used.
