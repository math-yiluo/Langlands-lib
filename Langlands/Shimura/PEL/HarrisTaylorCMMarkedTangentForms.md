# Marked Harris first-order lifts as polarized equivariant forms

This module proves `cmMarkedTangentFormsStatement`, that is,
`CMMarkedTangentFormsStatement` of `HarrisTaylorCMMarkedFormsReduction`. Let
\(\kappa\) be a field with a structure morphism
\(\beta\colon\operatorname{Spec}\kappa\to\operatorname{Spec}F\) to the spectrum of
the CM field \(F\) (equivalently a field map \(F\to\kappa\)), and
let \(X\) be an object of the pointed small-level groupoid of Harris and Taylor
over \(\kappa\), pointed by an algebraic closure (`cmResidueClosurePoint κ`).
Let \(B\) be the abelian scheme of its representative, with rational action
\(i\) of the coefficient algebra and the action
\(\rho=\) `cmLieCovectorAction β B i` on the Lie covectors
\(\operatorname{Hom}_\kappa(\operatorname{Lie}B,\kappa)\). For
\(R_k=\kappa\oplus\kappa^k\) with square-zero ideal \(J_k\), the theorem gives
equivalences

\[
e_k\colon \text{marked classes over }X\text{ at }R_k\;\simeq\;
\text{forms }\rho\text{ with values in }\kappa^k,
\]

from `MarkedClasses` of the pointed reduction functor to `forms ρ`, the
Rosati-balanced symmetric \(\kappa^k\)-valued bilinear forms on the Lie
covectors \(\operatorname{Hom}_\kappa(\operatorname{Lie}B,\kappa)\) (symmetric,
and \(b(\rho(a)u,v)=b(u,\rho(a^*)v)\)). They are natural in every \(\kappa\)-linear map
\(\varphi\colon\kappa^k\to\kappa^l\). For a marked representative \(Y\) at \(R_k\)
and **any** marking \(m\) of its pointed pullback along \(\varphi\), the class of
the pullback with \(m\) goes to `mapCoefficients ρ φ` of \(e_k\) of the class of
\(Y\). The hypotheses `_hdiv` and `_hn` of the statement are not used.

## A generic rigidity fact

`RigidMarkedFibre.iso_eq_of_subsingleton_aut`: in any category, if the only
automorphism of \(x\) is the identity, then any two isomorphisms
\(m,m'\colon y\cong x\) are equal. Indeed the composite
\(m\circ m'^{-1}\colon x\to x\), first \(m'^{-1}\) and then \(m\), is an
automorphism of \(x\), so \(m\circ m'^{-1}=\mathrm{id}_x\) and hence
\(m=m'\).

## Constant references (section `ConstantForms`)

This section works with an arbitrary prerequisite bundle `P₀`, a polarized
action `Y₀` of a rational star algebra \(D_0\) over a field \(\kappa_0\) over
\(\mathbb Q\), and the cover and tensor data of
`PolarizedWeilLevel.constantPolarizedGraphs`. These are a finite affine open
cover \(U_0\) with an inversion-compatible involution, a complement \(Q_0\) of
the finite-dimensional Hodge step \(F^1\), and for each \(n\) a Poincaré tensor
family at \(R_n\) with its `Perfect`, `HodgeCompatible`, `PolarizationSwap`
and `MarkingCompatible` hypotheses. Write \(G_n\) for the submodule
`constantPolarizedGraphs` of polarized graph parameters
\(F^1\to\kappa_0^n\otimes Q_0\). It is cut out by the reduced cross pairing at
\(n\) (`constantPolarizedCross`) and the action on \(F^1\).

- `constantPolarizedHodgeAction` is the action of \(D_0\) on \(F^1\) by the
  rational Hodge pullbacks `liftedHodgeRationalPullback` of the field action.
  This is the action that cuts out \(G_n\).
- `constantPolarizedHodgeAction_lie`: for a number field \(F_0\) and a morphism
  \(\varpi\colon\operatorname{Spec}\kappa_0\to\operatorname{Spec}F_0\)
  (equivalently a field map \(F_0\to\kappa_0\)), the duality `fieldHodgeLieDualEquiv` between
  \(F^1\) and the Lie covectors intertwines this action with
  `cmLieCovectorAction ϖ`. This is `fieldHodgeLieDualEquiv_action` of
  `HarrisTaylorCMFieldHodgeLie` for the zero ideal.
- `constantPolarizedFormsEquiv`: assume the family \((G_n)\) is stable under
  coefficient maps, i.e. `mapGraphCoefficients φ` sends \(G_k\) into \(G_l\).
  Then \(G_n\simeq\) `forms` of the Hodge action with values in
  \(\kappa_0^n\), for every \(n\). This is `finiteGraphFormsEquiv` of
  `FiniteCoefficientRosatiGraphs`, with the single cross pairing at \(n=1\) for
  all \(n\). Its one-coefficient hypothesis holds by definition, since \(G_1\) is
  the preimage of the forms under this pairing (`polarizedGraphSubmodule`).
- `constantPolarizedLieFormsEquiv` composes it with `formsCongr` along the
  duality and the intertwining above. The values are then the forms of
  `cmLieCovectorAction ϖ` on the Lie covectors.
- `constantPolarizedLieFormsEquiv_apply` unfolds this composite (`rfl`).
- `constantPolarizedLieFormsEquiv_map`: if \(f\in G_k\), \(f'\in G_l\) and
  \(f'\) is `mapGraphCoefficients φ f`, then the form of \(f'\) is
  `mapCoefficients` of the form of \(f\). The proof combines
  `finiteGraphFormsEquiv_map` with `formsCongr_mapCoefficients`.
- `constantPolarizedGraphs_closed_of_equiv`: let \(g_n\colon M_n\simeq G_n\) be
  bijections from a family of types such that, for every \(\varphi\) and
  \(x\in M_k\), some \(y\in M_l\) has \(g_l(y)=\) `mapGraphCoefficients φ` of
  \(g_k(x)\). Then \((G_n)\) is stable under coefficient maps, because every
  element of \(G_k\) is some \(g_k(x)\).
- `constantPolarizedLieCoordinates` is \(g_n\) followed by
  `constantPolarizedLieFormsEquiv`, using the stability just proved. Then
  `constantPolarizedLieCoordinates_map` states the naturality: whenever
  \(g_l(y)\) is the coefficient image of \(g_k(x)\), the coordinate of \(y\) is
  `mapCoefficients` of the coordinate of \(x\).

## The actual marked lifts

Fix \(\kappa\) over \(\mathbb Q\) with \(\gamma_0\colon\operatorname{Spec}\kappa\to\operatorname{Spec}F\),
a geometric point \(z\), a small level \(K\), and an object \(Y\) of the pointed
groupoid over \(\kappa\) at \(K\). Write \(B_\kappa\) for the abelian scheme of its
representative (`cmFieldRepresentative`).

- `cmMarkedFibreGraphEquiv_exists_coefficient`: with the cover and tensor data
  of `HarrisTaylorCMTangentGraphComparison` (including
  `DualEndomorphismCompatible`), for every marked class \(x\) at \(R_k\) and every
  \(\varphi\), some marked class at \(R_l\) has as graph parameter the image
  under \(\varphi\) of the graph parameter of \(x\). On a representative this is
  `exists_cmFirstOrderMarkedGraphCoefficients` of
  `HarrisTaylorCMTangentGraphNaturality`.
- `exists_cmMarkedLieFormsCoordinates_of_cover`: assume \(Y\) has no nontrivial
  automorphisms. For the same data there are equivalences \(e_k\) from the
  marked classes at \(R_k\) to `forms` of `cmLieCovectorAction γ₀` of the
  representative of \(Y\), with the naturality of the statement for every
  marking \(m\). The equivalences are `constantPolarizedLieCoordinates` for the
  bijections `cmMarkedFibreGraphEquiv` and the previous theorem. For naturality,
  `exists_cmFirstOrderMarkedGraphCoefficients` gives a marking \(m'\) whose
  class has the coefficient image as graph parameter. By
  `iso_eq_of_subsingleton_aut`, \(m=m'\), and
  `constantPolarizedLieCoordinates_map` concludes.
- `exists_cmMarkedLieFormsCoordinates` removes the cover and tensor data. It
  takes the finite affine cover `finiteAffineCover` of \(B_\kappa\) (quasi-compact
  over \(\operatorname{Spec}\kappa\)). It then passes to its inversion-adapted
  doubling `inversionCover` with the involution `swapChart`, which is
  inversion-compatible by `doubledCover_le_preimage` and involutive by
  `swapChart_swapChart`. The Hodge step is finite-dimensional because
  \(H^1_{\mathrm{dR}}\) is (`deRhamH1_finite_free_and_rank`), and it has a
  complement by `isComplemented_hodgeF1`. The tensor data are the Poincaré
  dual family `artinianPoincareDual` and the tensors `poincareTensorOf`, whose
  five hypotheses are `poincareTensorOf_perfect`,
  `poincareTensorOf_hodgeCompatible`, `poincareTensorOf_polarizationSwap`,
  `poincareTensorOf_markingCompatible` and
  `poincareTensorOf_dualEndomorphismCompatible` at \(J_k\).
- `cmMarkedTangentFormsStatement`: given \(\kappa\), \(\beta\), the level and
  \(X\), equip \(\kappa\) with the \(\mathbb Q\)-algebra structure through \(\beta\)
  and \(\mathbb Q\to F\). Equip \(\operatorname{Spec}\kappa\) with the finite étale
  roots of unity of the connected test `connectedSpecTest`. Then \(X\) has no
  nontrivial automorphisms by `cmLevelGroupoid_aut_subsingleton` of
  `HarrisTaylorCMLevelGroupoidPullback`. Its inputs are the small level and
  the connected, locally Noetherian base \(\operatorname{Spec}\kappa\) with the
  Lie naturality, torsion units, pair additivity and finite fibres of the
  field tests. The previous theorem then applies with
  \(\gamma_0=\beta\) and \(z=\) `cmResidueClosurePoint κ`.

## Sources

The marked fibres follow the small-level moduli classes of Harris and Taylor,
*The Geometry and Cohomology of Some Simple Shimura Varieties*, §III.1,
printed pp. 90–91 (PDF pp. 98–99). The classification of first-order lifts by Hodge steps, and the
polarization condition on them, follow Lan, *Arithmetic compactifications of
PEL-type Shimura varieties*, 14 March 2021 revision, Propositions 2.1.6.8 and
2.1.6.9 and Corollaries 2.2.2.2 and 2.2.4.8, printed pp. 136, 144 and 157 (PDF
pp. 164, 172 and 185).
