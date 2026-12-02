# Torsion étale cohomology after complex base change of the Harris CM tower

The module `Langlands.Shimura.PEL.HarrisTaylorCMComplexEtaleBaseChange`
constructs the complex base change and identifies its torsion étale cohomology
diagram with that over the algebraic closure of the reflex field.

For \(\phi:\bar F\to\mathbf C\), `cmHarrisComplexOverTower` composes
`cmGeometricOverTower` with base change along \(\operatorname{Spec}\phi\).
At level \(U\), `cmHarrisComplexProjectionToGeometric` is the projection
\(p:X_{U,\mathbf C}\to\bar X_U\). The theorem `cmHarrisComplexLevel_isPullback`
gives the Cartesian square with this projection and the two structure maps.

Write \(R=\texttt{HarrisCoefficientIntegers}\ K\ p_\ell\) for the ring of
integral coefficients, where \(p_\ell\) is the finite place of \(\mathbf Q\)
corresponding to \(\ell\). The definition `cmHarrisComplexTorsionCohomologyIso`
is an isomorphism of functors \(\mathbf N^{\mathrm{op}}\to\operatorname{Mod}_R\).
Its component at \(r\) is the canonical pullback
\[
H^i(\bar X_U,W_r)\longrightarrow H^i(X_{U,\mathbf C},p^*W_r).
\]
Here \(W_r\) is the stage of `cmHarrisGeometricCoefficientSystem`. The
isomorphism commutes with the transition maps of that system.

## Proof

The structure morphism of \(\bar X_U\) is smooth and proper by
`cmGeometricOverTower_smooth` and `cmGeometricOverTower_isProper`. Each \(W_r\)
is killed by \(\ell^r\) and finite locally constant by
`cmHarrisGeometricCoefficientSystem_powSMul_eq_zero` and
`cmHarrisGeometricCoefficientSystem_isFiniteLocallyConstant`. The field
\(\bar F\) is separably closed, so its local ring is strictly henselian,
and \(\ell^r\) is invertible there in characteristic zero.
`bijective_cohomologyPullback_app_of_smooth_of_isProper` applies to the
Cartesian square and \(W_r\), with `isSetFLC_sheafLift` supplying local
constancy after the coefficient universe lift. The resulting componentwise
isomorphisms form an isomorphism because `cohomologyPullback` is a natural
transformation in the coefficient sheaf.

## Source

This is the strictly henselian case of smooth proper specialization, applied
over an algebraically closed field. See J. S. Milne, *Étale Cohomology* (1980),
VI, Corollary 4.2, printed p. 230 (one-based PDF p. 244), under the registered
source ID `milne-1980-etale-cohomology`. The geometric-fibre identification
also follows from proper base change, as in SGA 4, Tome 3, Exposé XII,
Corollaire 5.2(iii), printed p. 89.
