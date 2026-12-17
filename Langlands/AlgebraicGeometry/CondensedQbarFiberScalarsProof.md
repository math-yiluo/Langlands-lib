# Scalar evaluation and linearity on geometric fibres

`Langlands.AlgebraicGeometry.condensedQbarFiberScalars` proves
[the two assertions of `CondensedQbarFiberScalarsStatement`](CondensedQbarFiberScalars.md).
Fix a prime \(\ell\), put \(L=\overline{\mathbf Q}_\ell\), and let \(X\)
be a scheme with Noetherian underlying space. Write \(F_x\) for geometric
evaluation at \(x\in X\) and \(A\) for `coeff ℓ X`. The proof applies to
all internal \(A\)-modules.

## One scalar for all modules

Let \(a:X\to L\) be a continuous function with values in a finite
extension of \(\mathbf Q_\ell\) inside \(L\). The regular-module
endomorphism \(f_a\) given by `condensedQbarScalar` determines a section
\(\sigma=f_a\circ\eta_A\) by evaluation at the unit. Write \(s_M\) for
multiplication by \(\sigma\) on \(M\), the component of
`coefficientFunctionAction`.

The key point in `commonScalar` is that there is a single \(r\in L\)
such that \(F_x(s_M)=r\,\mathrm{id}_{F_x(M)}\) for every \(M\).
`CarriesScalars` expresses the corresponding property for functors between
categories of internal modules. Given a source section, one can choose a
target section that describes the image of its action on every module.
Two formulas from `WeilConjectures.CategoryTheory.ModuleObjects.Linear`
provide the transport rules.

* For a lax monoidal functor \(G\), `Mod.globalSmul_mapMod` sends a
  section \(\sigma\) to \(G(\sigma)\circ\varepsilon_G\), where
  \(\varepsilon_G\) is the unit comparison.
* For restriction of scalars along a monoid isomorphism \(g:B\to R\),
  `Mod.globalSmul_comap` lets us take the section \(g^{-1}\circ\sigma\)
  of \(B\) for a section \(\sigma\) of \(R\).

The choices compose. A natural isomorphism of functors preserves this
property because its components commute with the target scalar action.
Thus the rules apply to geometric pullback, where extension along the
coefficient isomorphism is naturally isomorphic to restriction along its
inverse. They also apply to evaluation at the terminal pro-étale object
over \(\overline{\kappa(x)}\) followed by the field coefficient
identification. In abelian groups the resulting section \(\tau\) acts by
\(\tau(1)\), since the tensor unit is the group of integers up to universe
lift. `ordinary_smul` reads this action in the ordinary module structure
and removes the lift to obtain \(r\).

## Computing the scalar

On the regular module, \(s_A=f_a\). Indeed, both maps carry the unit to
\(\sigma\), and `Mod.regular_hom_ext` says this determines the map.
Let \(c:F_x(A)\simeq L\) be `fiberRegularCoordinates`. Linearity gives

\[
 c\bigl(F_x(f_a)(c^{-1}(1))\bigr)=c\bigl(r\,c^{-1}(1)\bigr)=r.
\]

The left side is `regularScalarValue`. Here the Noetherian hypothesis
allows us to apply `condensedQbar_canonical_coefficient_properties`
from `WeilConjectures.AlgebraicGeometry.CondensedQbarFunctionCoefficients`.
Its `fiber_scalar` formula at the identity object of the site gives
\(a(x)\) for the same expression. Hence \(r=a(x)\) for every module.

## The unique linear lift

Every \(r\in L\) lies in the finite extension \(\mathbf Q_\ell(r)\), so
the constant function with value \(r\) is an allowed coefficient.
Its action on \(M\) induces multiplication by \(r\) at both \(x\) and
\(y\). Naturality of a transformation \(\alpha\) of the underlying
abelian-group functors against this endomorphism gives
\(\alpha_M(rm)=r\alpha_M(m)\). Thus each additive component defines an
\(L\)-linear map. In `lift`, faithfulness of the forgetful functor makes
the original naturality squares suffice for these linear maps and forces
any other lift to agree componentwise.
