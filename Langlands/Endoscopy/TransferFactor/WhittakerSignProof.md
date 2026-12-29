# The square of the common Whittaker epsilon factor

`Langlands.Endoscopy.TransferFactor.Whittaker.epsilonSign` proves
[EpsilonSignStatement](WhittakerSign.md). For the
[virtual representation](WhittakerArtin.md) $V=V_G-V_H$ of the two splitting
tori, the theorem gives
$$
  \varepsilon_L(V,\psi)^2=\det(V)(-1)\in\{1,-1\}.
$$
The proof works for every continuous homomorphism
$q:W_E\to\operatorname{Gal}(K/E)$ in the p-adic common-closure model with
the supplied reciprocity family, system of local constants and self-dual
measure for $\psi$. It requires no equality between the ranks of the tori.

## Self-duality of the virtual class

For each splitting torus, a finite extension inside the separable closure splits
the torus. Its fixing subgroup acts trivially on the character lattice. The
index of that subgroup is the field degree, so the kernel of the lattice action
also has finite index (`torus_selfDual`). `invariant_form` applies
[`Langlands.Representation.latticeSelfDuality`](../../Representation/LatticeSelfDualityProof.md)
to the finite image of this action. Over $\mathbb C$ it gives a nondegenerate
invariant bilinear form.
In `selfDual_pullback`, evaluating invariance on $x$ and $q(w^{-1})y$ gives
$$
  b(q(w)x,y)=b(x,q(w^{-1})y).
$$
Thus the linear equivalence to the dual intertwines the two Weil actions.
Genuine representation equivalences give equal classes in the exact
Grothendieck group, and `continuousDual` preserves subtraction. This proves
self-duality of $V_G-V_H$.

## The determinant at $-1$

For any self-dual virtual class, `selfDual_sign` chooses a Weil lift of $-1$
using `CommonClosure.exists_reciprocityUnits_eq`. It applies
[`Langlands.Endoscopy.GenericIntertwining.contragredientProduct`](../GenericIntertwining/ContragredientProductProof.md)
at that lift. Both factors use the same $\psi$ and self-dual measure, so
self-duality makes the product the square of the local constant.
`fieldDeterminant_reciprocityUnits` identifies the right side with
the determinant character of $E^\times$ evaluated at $-1$. That value squares
to one by multiplicativity. Passing to $\mathbb C$ gives the two possible
values, which lift back to $\mathbb C^\times$.

Kottwitz and Shelstad give the square identity in *Foundations of twisted
endoscopy*, §5.3, p. 65. In *On splitting invariants and sign conventions in
endoscopic transfer*, §5.5, p. 15, both (5.5.1) and (5.5.2) use the same
$\varepsilon_L(V,\psi)$. The sign describes its square, so when that sign
is $-1$ the scalar differs from its inverse.
