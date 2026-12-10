# Finite levels of lisse systems as condensed modules

This module proves `LevelUnitsIsoStatement` from
`Langlands.Geometry.LambdaAdicComparisonInputs`, as the theorem
`levelUnitsIso`. Let \(\mathcal O\) be a complete discrete valuation ring
with finite residue field of characteristic \(\ell\), presented by a
`CoefficientPresentation` as the ring of integers \(\mathcal O_E\) of a
finite extension \(E\) of \(\mathbb Q_\ell\). Let \(L\) be a lisse system on
a separated finite-type scheme \(X\) over an algebraic closure of a finite
field of characteristic different from \(\ell\). For every level \(n\), the
unit
\[
  M \longrightarrow \mathcal O_{E,X}\otimes_{\mathcal O_E} M,\qquad
  M = \nu^* L_n ,
\]
of extension of scalars along `discreteToIntegral P X`, from the constant
ring sheaf \(\mathcal O_E\) (discrete topology) to the condensed integral
coefficients \(\mathcal O_{E,X}\) on \(X_{\text{proét}}\), is an
isomorphism (`levelUnit`). This is the statement, used in Bhatt and
Scholze, *The pro-étale topology for schemes*, §6.8
(`bhatt-scholze-2015-proetale-topology`), that a sheaf of
\(\mathcal O_E/\varpi^n\)-modules on \(X_{\text{proét}}\) is the same
whether it is regarded as a module over the discrete or over the condensed
ring \(\mathcal O_E\): on \(\varpi^n\)-torsion the two rings agree.

The proof does not follow a written argument of the source; it uses the
reduction modulo \(k=\ell^{\,n+1}\) instead of a power of the uniformizer.

## Torsion of the levels

`lisseLevel_torsion` shows that \(\ell^{\,n+1}\) acts by zero on the level
\(L_n\) when \(\ell\) lies in the maximal ideal \(\mathfrak m\). By the
definition of a lisse reduction system (`IsLisseReductionSystem`), the
transition map identifies the fibre of \(L_n\) at a geometric point with
the quotient of the fibre of \(L_{n+1}\) by \(\mathfrak m^{n+1}\), and
\(\ell^{\,n+1}\in\mathfrak m^{n+1}\).
The fibre functors at the points `Scheme.pointSmallEtale` are jointly
faithful (`Scheme.isConservativeFamilyOfPoints_pointSmallEtale'`) and
additive, being left adjoints to skyscraper sheaves, so the vanishing on
fibres gives the vanishing of \(\ell^{\,n+1}\cdot\mathrm{id}\).

`discreteLevel_torsion` transports this to \(M=\nu^*L_n\), the image of
\(L_n\) under `discreteLevel P X`. Each of the functors composed in
`discreteLevel` is additive: the instances `CategoryTheory.sheafCompose_additive`
(postcomposition of sheaves with an additive functor),
`modToSheafModule_additive` and `modConstRingSheafEquivalence_inverse_additive`
(module objects over a constant ring sheaf as sheaves of modules), and
`discreteLevel_additive` for the composite.

## The two reductions

`reductionAb` is the reduction \(\mathcal O_E\to\mathcal O_E/\ell^m\) as a
map of abelian groups, and `shortExact_reductionAb` shows that
\(0\to\mathcal O_E\xrightarrow{\ell^m}\mathcal O_E\to\mathcal O_E/\ell^m\to0\)
is short exact (multiplication by \(\ell^m\) is injective on
\(\mathcal O_E\subset\overline{\mathbb Q}_\ell\)).
Applying the exact constant sheaf functor on \(X_{\text{proét}}\) gives the
reduction `constReduction` of constant ring sheaves and the short exact
sequence `shortExact_constReduction`.

On the condensed side the reduction is
`ProEtale.integersModPowReduction X ℓ E m`, with the short exact sequence
`ProEtale.shortExact_integersModPowReduction` of the Weil Conjectures
package. `constRingSheafToCondensedRingObj_comp_integersModPowReduction`
shows that the comparison of discrete with condensed coefficients commutes
with the reductions:
\[
  \mathcal O_E \to \mathcal O_{E,X} \to (\mathcal O_E/\ell^m)_X
  \;=\;
  \mathcal O_E \to \mathcal O_E/\ell^m \to (\mathcal O_E/\ell^m)_X .
\]
It reduces, by naturality of the comparisons
`ProEtale.constantSheafToUpperStarToSpecZ` and
`ProEtale.constantSheafToPointUpperStar`, to the analogous square of
condensed abelian groups, `constRingSheafToContinuousMapRingObj_comp_reduction`.
Since \(\mathcal O_E/\ell^m\) is finite and discrete, the last comparison
\((\mathcal O_E/\ell^m)_{\text{const}}\to(\mathcal O_E/\ell^m)_X\) is an
isomorphism (package instance for `ProEtale.constRingSheafToCondensedRingObj`).

## Units of extension of scalars

Three general facts about module objects over commutative monoids in a
monoidal category are used.

* `isIso_extendRestrictAdjunction_unit_app_of_zsmul`: if
  \(0\to R\xrightarrow{k}R\xrightarrow{\varphi}S\to0\) is short exact and
  \(k\) acts by zero on the \(R\)-module \(M\), then the unit
  \(M\to S\otimes_R M\) is an isomorphism. By the package lemma
  `Mod.exact_extendUnit`, \(M\xrightarrow{k}M\to S\otimes_R M\to0\) is exact,
  so the unit is an epimorphism with kernel the image of \(k=0\).
* `zsmul_id_extendScalars_obj_eq_zero`: if \(k\) acts by zero on \(M\), it
  acts by zero on \(S\otimes_R M\), extension of scalars being additive as a
  left adjoint.
* `isIso_extendRestrictAdjunction_unit_app_of_comp`: for
  \(R\xrightarrow{\varphi}S\xrightarrow{\psi}S'\), if the unit along
  \(\varphi\psi\) is an isomorphism at \(M\) and the unit along \(\psi\) is an
  isomorphism at \(S\otimes_R M\), then the unit along \(\varphi\) is an
  isomorphism at \(M\). This compares the adjunction for \(\varphi\psi\) with
  the composite of the adjunctions along the isomorphism
  `Mod.comapComp` of restrictions (`unit_conjugateEquiv_symm`).

## Assembly

`isIso_levelUnit_app` takes \(\varphi\) = `discreteToIntegral P X`,
\(\psi\) = `ProEtale.integersModPowReduction X ℓ E (n + 1)` and
\(k=\ell^{\,n+1}\). The sequence
\(0\to\mathcal O_E\xrightarrow{k}\mathcal O_E\xrightarrow{\varphi\psi}
(\mathcal O_E/k)_X\to0\) is isomorphic, by the commuting square and the
finite comparison isomorphism, to the short exact sequence
`shortExact_constReduction`; since \(k\) kills \(M\), the unit along
\(\varphi\psi\) at \(M\) is an isomorphism. The sequence for \(\psi\) is
`ProEtale.shortExact_integersModPowReduction`, and \(k\) kills
\(\mathcal O_{E,X}\otimes M\); so the unit along \(\psi\) at it is an
isomorphism. The third fact gives the claim for \(\varphi\).

`levelUnitsIso` applies this to the levels of a lisse system. The hypothesis
\(\ell=\operatorname{char}(\mathcal O/\mathfrak m)\) of the statement gives
\(\ell\in\mathfrak m\) (`natCast_mem_maximalIdeal`). The remaining
hypotheses of `LevelUnitsIsoStatement` (the finite base field and its
characteristic \(\neq\ell\), the separated finite-type structure of \(X\),
completeness of \(\mathcal O\) and the fraction field) are not needed by
the proof.
