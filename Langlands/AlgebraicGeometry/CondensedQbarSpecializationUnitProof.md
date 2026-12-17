# Normalization on the regular module

`Langlands.AlgebraicGeometry.condensedQbarSpecializationUnit` proves
`CondensedQbarSpecializationUnitStatement` for every prime \(\ell\) and
scheme \(X\). Write \(R\) for `coeff ℓ X`, \(F_x\) for the geometric
fibre functor, and \(c_x\) for `fiberRegularCoordinates ℓ X x`, the linear
identification of the fibre of the regular module with
\(\overline{\mathbf Q}_\ell\).

## The coordinate of a unit germ

For a monoid in abelian sheaves, `unitAt` takes the image of the integer
one under the presheaf unit. Restriction preserves this section by
naturality. A monoid morphism preserves it by the unit axiom.
For the geometric point \(p\) at \(x\), the adjunction unit
\(R\to p_*p^*R\) is such a morphism. The monoidal comparison for direct
image (`push_unit`) identifies the unit over \(U\) of \(p_*p^*R\) with
the unit of \(p^*R\) over the base change of \(U\). Restricting along
any lift \(a\) therefore gives the unit of \(p^*R\) over the terminal
object of the geometric field's site. This computes the section used in
`condensedQbarGerm` before `geometricFiberForgetIso`.

To compute its coordinate, `regular_pullback` composes the forgetful
comparison for module pullback with `condensedQbarRegularPullbackIso`.
The unit of scalar extension cancels with the comparison for extension
along an isomorphism, leaving `condensedPullbackHom`. This coefficient
map preserves the unit. At the terminal object the monoid isomorphism
`fieldCoefficientIso` sends that unit to the scalar one. Thus `germ`
gives \(c_x(\operatorname{germ}_{x,a}(1_U))=1\) for every lift.

## Transport of all vectors

Let \(f:\Phi_s\to\Phi_t\) be a morphism of the chosen site points and
let \(L\) be the regular-module component of a given natural linear
transformation \(F_t\to F_s\) transporting germs along \(f\). Choose the
lift \(a\) at \(t\) on the identity object \(U=X\) and put
\(v=\operatorname{germ}_{t,a}(1_U)\). By `TransportsGeometricGerms`,
\(Lv\) is the germ of the same section at the image lift at \(s\).
Hence \(c_t(v)=c_s(Lv)=1\). Injectivity of \(c_t\) gives \(z=c_t(z)v\),
so `linear_identity` yields
\[
  c_s(Lz)=c_t(z)\,c_s(Lv)=c_t(z).
\]

This argument needs no Noetherian hypothesis and assumes the transport
is given. It handles the coefficient target of the local alternating
form in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.1.4
(p. 112), used in the proof of Lemma 7.7.5 (p. 130). Compatibility of
the pairing itself is a separate assertion.
