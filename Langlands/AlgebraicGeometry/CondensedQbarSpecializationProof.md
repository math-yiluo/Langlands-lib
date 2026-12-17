# Linear specialization on geometric fibres

`Langlands.AlgebraicGeometry.condensedQbarSpecialization` proves
[`CondensedQbarSpecializationStatement`](CondensedQbarSpecialization.md).
Fix a prime \(\ell\) and a scheme \(X\) with Noetherian underlying space.
For an internal module \(M\) over the condensed \(\overline{\mathbf Q}_\ell\)
coefficient ring on the pro-étale site of \(X\), let \(P_M\) be its underlying
sheaf of abelian groups. Write \(F_x\) for the geometric fibre functor at
\(x\), \(A_x\) for its composite with the forgetful functor to abelian
groups and \(S_x(M)\) for the stalk of \(P_M\) at the point \(\Phi_x\)
defined by the chosen algebraic closure of \(\kappa(x)\).

## A single germ represents each element

In `compare`, apply [`proEtaleGeometricEvaluation`](ProEtaleGeometricEvaluationProof.md)
to \(P_M\). It identifies \(S_x(M)\) with evaluation of the geometric
pullback of \(P_M\) at the terminal object. Composing with
`geometricFiberForgetIso` gives a natural isomorphism \(e_x:S_x\simeq A_x\).
For a lift \(a\in\Phi_x(U)\), let \(i_{x,U,a}:P_M(U)\to S_x(M)\) denote
the colimit map. The comparison formula sends this map to the pullback
unit followed by restriction along the section defined by \(a\) and the
underlying group comparison. Thus the germ map `condensedQbarGerm` is
\[
  g_{x,U,a}=e_{x,M}\circ i_{x,U,a}.
\]

Given \(z\in F_x(M)\), `represent` applies `toPresheafFiber_jointly_surjective`
to \(e_{x,M}^{-1}(z)\). Since the stalk is a filtered colimit of abelian
groups, this element is \(i_{x,U,a}(m)\) for a single pointed neighbourhood
and section \(m\in P_M(U)\). Applying \(e_{x,M}\) gives \(z=g_{x,U,a}(m)\).

## Transport and linearity

A morphism \(f:\Phi_s\to\Phi_t\) acts on lifts by maps
\(f_U:\Phi_t(U)\to\Phi_s(U)\). On stalks it induces a natural transformation
\(d:S_t\to S_s\). Its defining colimit formula, `germ_map`, is
\[
  d_M\circ i_{t,U,a}=i_{s,U,f_U(a)}.
\]
In `transport` the composite \(\delta=e_s\circ d\circ e_t^{-1}\) is a
natural transformation \(A_t\to A_s\) on internal modules. The second
part of [`condensedQbarFiberScalars`](CondensedQbarFiberScalarsProof.md)
applies under the Noetherian hypothesis and lifts \(\delta\) to a natural
linear transformation \(\alpha:F_t\to F_s\). The reason is that naturality
against multiplication by any constant coefficient forces the additive
maps to commute with that scalar on both fibres.

Cancelling \(e_{t,M}^{-1}\circ e_{t,M}\) and applying `germ_map` gives
\[
  \alpha_M(g_{t,U,a}(m))=g_{s,U,f_U(a)}(m).
\]
For this fixed \(f\), any other transformation satisfying the formula
agrees with \(\alpha_M\) on every element by `represent`. Equality of the
linear maps for every \(M\) gives equality of the natural transformations.

Finally, if \(s\) specializes to \(t\),
[`proEtaleGeometricSpecialization`](ProEtaleGeometricSpecializationProof.md)
supplies such an \(f\). Applying `transport` gives the map from the special
fibre at \(t\) to the more general fibre at \(s\). This is the direction
used for Tate modules in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, Lemma 7.7.5, p. 130. Compatibility with a polarization is a separate
assertion.
