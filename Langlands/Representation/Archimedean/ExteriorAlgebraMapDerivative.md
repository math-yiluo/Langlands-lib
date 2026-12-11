# The derivative of an induced map on an exterior algebra along a curve

This module, namespace `Langlands.Archimedean`, differentiates the curve \(t\mapsto\Lambda g(t)\)
of algebra endomorphisms of an exterior algebra induced by a curve \(g(t)\) of linear maps
through the identity. The derivative is the derivation of the exterior algebra extending the
derivative of \(g\). The module `Langlands.Representation.Archimedean.ExteriorPowerDerivation`
does the same for a single exterior power \(\Lambda^q\); this module works on the whole
exterior algebra, characterizing the derivation by its values on products.

Derivatives are in the weak sense used in `ExteriorPowerDerivation`: a curve \(t\mapsto v(t)\)
in a complex vector space has derivative \(v'\) at \(0\) when \(t\mapsto\mu(v(t))\) has
derivative \(\mu(v')\) at \(0\) for every linear form \(\mu\) (real variable \(t\), complex
values).

## Statements

- `derivation_ιMulti`: let \(A\) be an endomorphism of a complex vector space \(V\) and \(D\) an
  endomorphism of \(\Lambda V\) with \(D1=0\) and
  \(D(v\wedge\omega)=Av\wedge\omega+v\wedge D\omega\). Then
  \(D(x_0\wedge\dots\wedge x_{n-1})=\sum_i x_0\wedge\dots\wedge Ax_i\wedge\dots\wedge x_{n-1}\).
  By induction on \(n\), splitting off the first factor.
- `hasDerivAt_exteriorAlgebra_map`: let \(V\) be finite-dimensional, \(g\colon\mathbb R\to
  \operatorname{End}V\) with \(g(0)=1\) and weak derivative \(A\) at \(0\) (for every \(v\) and
  every linear form \(\mu\), \(t\mapsto\mu(g(t)v)\) has derivative \(\mu(Av)\) at \(0\)), and
  \(D\) as above. Then for every \(\omega\in\Lambda V\) and every linear form \(\ell\) on
  \(\Lambda V\), \(t\mapsto\ell(\Lambda g(t)\,\omega)\) has derivative \(\ell(D\omega)\) at
  \(0\). The products \(x_0\wedge\dots\wedge x_{n-1}\) span \(\Lambda V\)
  (`ExteriorAlgebra.ιMulti_span`), and both sides are linear in \(\omega\), so it suffices to
  treat a product. There \(\ell(\Lambda g(t)(x_0\wedge\dots\wedge x_{n-1}))=
  \Phi(g(t)x_0,\dots,g(t)x_{n-1})\) for the multilinear form
  \(\Phi=\ell\circ(\text{exterior product})\), and the product rule
  `hasDerivAt_multilinear_of_weak` of `ExteriorPowerDerivation` gives the derivative
  \(\sum_i\Phi(x_0,\dots,Ax_i,\dots,x_{n-1})=\ell(D(x_0\wedge\dots\wedge x_{n-1}))\) by
  `derivation_ιMulti`.
- `hasDerivAt_transposeMap`: let \(\mathfrak g\) be a finite-dimensional complex Lie algebra
  with a basis \(e\), \(x\in\mathfrak g\), and \(h\colon\mathbb R\to\operatorname{End}\mathfrak g\)
  with \(h(0)=1\) such that \(t\mapsto\varphi(h(t)y)\) has derivative \(-\varphi([x,y])\) at
  \(0\) for all \(y\) and \(\varphi\). Then on \(\Lambda\mathfrak g^*\),
  \(t\mapsto\ell(\Lambda(h(t)^*)\omega)\) has derivative \(\ell(\lambda(x)\omega)\) at \(0\),
  where \(\lambda(x)\) is `Langlands.CliffordWigner.lam` for exterior multiplication and
  contraction. The transposes \(h(t)^*\) have weak derivative \(-(\operatorname{ad}x)^*\): a
  linear form on \(\mathfrak g^*\) is evaluation at a vector (`Module.evalEquiv`, finite
  dimension). The derivation hypotheses for \(D=\lambda(x)\) are `lam_one` and `lam_ι_mul` of
  `Langlands.Algebra.DualExteriorCAR`.

For a curve \(h(t)=\operatorname{Ad}(\exp(-tx))\), the hypothesis of `hasDerivAt_transposeMap`
holds, and \(\Lambda(h(t)^*)\) is the action of \(\exp(tx)\) on \(\Lambda\mathfrak g^*\) by the
coadjoint representation; this module itself states only the derivative along an abstract
curve.
