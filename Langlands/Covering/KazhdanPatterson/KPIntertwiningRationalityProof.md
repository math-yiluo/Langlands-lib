# Proof of the Laurent continuation of the pole-cleared standard genuine intertwiners

This module proves `kpIntertwiningRationality :
KPIntertwiningRationalityStatement.{u}` (statement module
`Langlands.Covering.KazhdanPatterson.KPIntertwiningRationalityStatement`).

Let \(F\) be a nonarchimedean local field with \((n:F)\ne0\), \(\widetilde G\)
the extension of \(\mathrm{GL}_{s+1}(F)\) by a central cocycle \(\sigma\) with
values in \(\mu_n(F)\) whose values on the diagonal torus are given by
`torusPairing H c`, with a local splitting \(D\); the statement takes
\(\sigma\) to be the Steinberg cocycle `steinbergKPCocycle`, and the proof uses
only the torus formula. For a datum \(P\), a permutation \(w\) with a lift
\(g\) of its permutation matrix, a uniformizing element \(\varpi\) and a Haar
measure \(\mu\) on the lifted inversion subgroup, the statement asks for a
family \(R_z\), \(z\in(\mathbb C^\times)^{s+1}\), of intertwiners from the
principal series of the unramified twist \(P_z\) to that of its Weyl pullback
such that

1. for every vector \(f\) and point \(x\), the scalar value at \(x\) of
   \(R_z(S_zf)\) is a finite Laurent polynomial in \(z\), where \(S_z\) is
   the unramified section isomorphism `unramifiedSectionEquiv`; and
2. on the convergence chamber `kpUnramifiedConvergenceChamber`, \(R_z\) is
   the standard integral of \(P_z\) for \(\mu\)
   (`HasKPIntertwiningIntegral`) multiplied by the product of the reciprocal
   Euler factors of the roots inverted by \(w\)
   (`kpIntertwiningRegularizingFactor`).

This is Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), Proposition I.2.3(b) together with the continuation on p. 66 (PDF
p. 33).

## Route

The module `KPIntertwiningLaurentInduction` proves that the regularized
scalar integral of \(S_zf\) at \(x\), for the coordinate measure, is a finite
Laurent function of \(z\) on the chamber. The source continues the operator
from this polynomial dependence. Here the continuation is built from scalar
functions: for each \(f\) and \(x\) take the polynomial \(p(f,x)\). Every
identity needed to see that \(z\mapsto p(\cdot,\cdot)(z)\) defines an
intertwiner holds on the chamber, where the integral is an intertwiner, and
both sides are finite Laurent functions of \(z\). The chamber is open and
nonempty (`isOpen_kpUnramifiedConvergenceChamber`,
`kpUnramifiedConvergenceChamber_nonempty`), so the identities hold at every
\(z\) (`finiteLaurent_eq_of_eqOn_open`).

## Declarations

- `IsFiniteLaurentOn.apply_eq_of_eqOn_open`: two finite Laurent functions on
  the whole torus that agree on a nonempty open set agree everywhere.
- `isFiniteLaurentOn_unramifiedTorusCharacter_comp`: at a fixed covered
  torus element the unramified torus character at \(z\circ\pi\) is a Laurent
  monomial in \(z\).
- `unramifiedTwist_weylTwist_character`: the character of the Weyl pullback
  of \(P_z\) is that of the Weyl pullback of \(P\) times the unramified torus
  character at \(z\circ w^{-1}\)
  (`kpUnramifiedTorusCharacter_torusPermutationConj`).
- `exists_hasKPIntertwiningIntegral_of_mem_chamber`: on the chamber the
  standard integral of \(P_z\) for the coordinate measure is realized by an
  intertwiner (`exists_hasKPIntertwiningIntegral_coordinate` of the module
  `KPIntertwiningConvergenceProof`, with the power root condition from
  `powerRootCondition_of_mem_kpUnramifiedConvergenceChamber`).
- `IsKPRegularizedPolynomialFamily p`: for every \(z\) in the chamber, every
  intertwiner \(I\) realizing the standard integral of \(P_z\) for the
  coordinate measure, every \(f\) and \(x\),
  \[
  p(f,x)(z)=\mathrm{kpIntertwiningRegularizingFactor}(\varpi,w,\omega_z)
    \cdot S_{I(S_zf)}(x).
  \]
- `exists_isKPRegularizedPolynomialFamily`: such a family exists. It is
  chosen from `isFiniteLaurentOn_regularizedCoordinateIntegral`, since
  \(S_{I(S_zf)}(x)\) is the coordinate integral.
- `unramifiedSectionEquiv_symm_scalarValue`,
  `unramifiedSectionEquiv_symm_action_scalarValue`: the scalar value of
  \(S_z^{-1}v\) at \(t\) is \(\Phi_z(t)^{-1}S_v(t)\), with \(\Phi_z\) the
  unramified multiplier; in particular the scalar value of
  \(S_z^{-1}(\rho_z(y)S_zf)\) at \(t\) is
  \(\Phi_z(t)^{-1}S_{S_zf}(ty)\).
- `exists_openSubgroup_unramifiedAction_fixed`: for \(f\) and \(y\) there is
  one open subgroup fixing \(S_z^{-1}(\rho_z(y)S_zf)\) for every \(z\):
  the intersection of the preimage of \(\mathrm{GL}_{s+1}(\mathcal O)\) with
  the conjugate by \(y\) of an open subgroup fixing \(S_f\) inside it.
- `isFiniteLaurentOn_multiplier_inv_mul_scalarValue`:
  \(z\mapsto\Phi_z(t)^{-1}S_{S_zf}(ty)\) is a finite Laurent function.
- Properties of a regularizing family \(p\), each proved by comparing finite
  Laurent functions on the chamber:
  - `IsKPRegularizedPolynomialFamily.add`, `.smul`, `.eval_sum_smul`:
    \(p\) is linear in \(f\);
  - `.unipotent_mul`: \(p(f,ux)=p(f,x)\) for \(u\) in the lifted upper
    unipotent group `kpWhittakerSubgroup`;
  - `.eval_torus_mul`: \(p(f,ax)(z)=\delta^{1/2}(a)\,\chi(a)\,
    \nu_{z\circ w^{-1}}(a)\,p(f,x)(z)\) for \(a\) in the inducing subgroup of
    the Weyl pullback of \(P\), with \(\chi\) its character;
  - `.eval_action`: the value at \(z\) of \(p(S_z^{-1}(\rho_z(y)S_zf),x)\) is
    \(p(f,xy)(z)\). Both sides are expanded, by
    `exists_scalarValue_interpolation` applied to the open subgroup of
    `exists_openSubgroup_unramifiedAction_fixed`, as
    \(\sum_{t\in X}\Phi_z(t)^{-1}S_{S_zf}(ty)\,p(e_t,x)(z)\): the left side for
    every \(z\) by linearity, the right side on the chamber by the
    intertwining property of the standard integral and then everywhere.
- `exists_isKPRegularizedIntegralFamily_smul`: for \(C\ne\infty\), the
  statement holds for \(C\) times the coordinate measure. Put
  \(A_z(v,x)=C\cdot p(S_z^{-1}v,x)(z)\). The properties above say that
  \(A_z(v,\cdot)\) is the scalar function of a vector of the principal series
  of the Weyl pullback of \(P_z\)
  (`KPPrincipalSeriesCharacter.exists_scalarValue_eq` of the module
  `KPScalarIntertwiner`), and that \(v\mapsto A_z(v,\cdot)\) is linear and
  compatible with right translation, so
  `KPPrincipalSeriesCharacter.exists_intertwiner_of_scalar` gives the
  intertwiner \(R_z\). Condition 1 holds with the polynomial
  \(C\cdot p(f,x)\). On the chamber \(C\cdot I\) realizes the integral for
  \(C\) times the coordinate measure, and \(R_z\) equals the regularizing
  factor times \(C\cdot I\) because their scalar values agree
  (`scalarValue_injective`).
- `kpIntertwiningRationalityAtCover`: the statement at a fixed cover with
  the torus formula. With the Borel structure on \(F\), every Haar measure on
  the lifted inversion subgroup is a finite multiple of the coordinate
  measure of `Measure.addHaar` (`exists_eq_smul_kpInversionMeasure`).
- `kpIntertwiningRationality`: the statement, by
  `kpIntertwiningRationalityAtCover`.
