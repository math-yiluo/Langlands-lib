# Relative dualizing complexes in a product family

Let \(\ell\) be prime and let \(k\) be a field of prime characteristic
different from \(\ell\). All schemes are objects of the category over
\(\operatorname{Spec} k\) that are separated and of finite type over \(k\)
(locally of finite type and quasi-compact). The coefficient category
\(D(X)\) is the bounded constructible category of weil-conjectures with
\(\overline{\mathbf Q}_{\ell}\) coefficients, represented by
`Profinite.padicAlgClRingObj ℓ`. Write \(f^*\) for its ordinary pullback,
\(f^!\) for its exceptional inverse image, \(\mathbf 1_X\) for the unit, and
\(K_X\) (`dualizingComplex' ℓ X`) for the dualizing complex.

## Exceptional base change of the relative dualizing complex

For a cartesian square with \(g' : X' \to X\), \(f' : X' \to Y'\),
\(f : X \to Y\) and \(g : Y' \to Y\), the morphism
`relativeDualizingBaseChange`
\[
  g'^* f^! \mathbf 1_Y \to f'^! g^* \mathbf 1_Y \cong f'^! \mathbf 1_{Y'}
\]
is exceptional base change at the unit, followed by the identification
\(g^* \mathbf 1_Y \cong \mathbf 1_{Y'}\).

- `relativeDualizingBaseChange_identity`: for the square with two identity
  arrows, it is the identity comparison \(\mathrm{id}^* \cong \mathrm{id}\) at
  \(f^! \mathbf 1_Y\). The proof transposes the identity formula for
  compact-support base change through the exceptional adjunction.
- `relativeDualizingBaseChange_paste_horiz`: for two horizontally pasted
  cartesian squares, it is the composite of the two morphisms, after the
  composition comparison for ordinary pullback. The proof uses pasting of
  exceptional base change, its naturality in the coefficient complex, and
  the compatibility of the unit identification with composition.

## Constant coefficients

`upperStarFromPointIso` (module `ConstantSupportedClass`) compares pulling a
complex back from the base point in two steps with pulling it back directly.
`upperStarFromPointIso_atIdentity` shows that along the identity it is the
identity comparison for ordinary pullback.

Let \(X\) be smooth of relative dimension \(1\) over \(k\), with structure map
\(\pi_X : X \to \operatorname{Spec} k\). The isomorphism
`dualizingCurveToConstant`
\[
  K_X \cong \pi_X^* \overline{\mathbf Q}_{\ell}(1)[2]
\]
is the inverse of the smooth purity map of weil-conjectures, followed by
the pullback isomorphism for the shifted Tate twist.

## Product families

Let \(X\) be the product of \(A\) and a parameter scheme \(T\) over \(k\), with
projections \(q : X \to A\) and \(p : X \to T\). Let \(C\) be a complex on the
point and \(\nu : \pi_A^* C \to K_A\). The morphism
`relativeDualizingFromConstant`
\[
  \pi_X^* C \cong q^* \pi_A^* C \xrightarrow{q^* \nu} q^* K_A
  \to p^! \mathbf 1_T
\]
uses `relativeDualizingBaseChange` for the product square in the last step.

- `relativeDualizingFromConstant_baseChange`: for a cartesian square
  \(j : X' \to X\), \(p' : X' \to T'\) over \(t : T' \to T\), the pullback of
  this morphism along \(j\), followed by `relativeDualizingBaseChange` for
  that square, is the same construction for the pasted product square with
  the projection \(q \circ j : X' \to A\). This follows from the horizontal pasting law
  and naturality of the composition comparison.
- `relativeDualizingFromConstant_rationalFibre`: on the fibre over a
  rational point of \(T\), with \(j : A \to X\) such that \(q \circ j\) is the
  identity, the comparison obtained in this way is \(\nu\) itself. This
  follows from the previous item and the identity law.
