# σ-discrete series under a change of coefficient rings

This module shows that the predicates on the local side of
`Langlands.BaseChange.SigmaDiscreteRegularDescentStatement` are invariant
under a change of the coefficient ring by a ring isomorphism that is a
homeomorphism. For such an isomorphism \(b : E' \simeq E\),
`generalLinearRingEquiv b hb hb'` is the entrywise topological group
isomorphism \(\kappa_b : \mathrm{GL}_n(E') \simeq \mathrm{GL}_n(E)\), and a
representation \(\tau\) of \(\mathrm{GL}_n(E)\) pulls back to
\(\tau \circ \kappa_b\).

## Two general lemmas

- `IsTemperedRep.comp_continuousMulEquiv`: temperedness (`IsTemperedRep`,
  for every Haar measure on the Borel central quotient) pulls back along any
  topological group isomorphism \(e : H \simeq G\). For a Haar measure
  \(\mu\) on \(H/Z(H)\), the pushforward along `centralQuotientCongr e` is a
  Haar measure on \(G/Z(G)\) (Mathlib's
  `ContinuousMulEquiv.isHaarMeasure_map`), and
  `isTemperedModCenter_comp_continuousMulEquiv` changes variables.
- `equivOfCompSurjective`: an isomorphism between the pullbacks
  \(\rho \circ f\) and \(\rho' \circ f\) along a surjective group
  homomorphism \(f\) is an isomorphism between \(\rho\) and \(\rho'\), with
  the same linear map.

## Block shapes

For a block shape \(B\) of \(n\), `leviRingEquiv b hb hb' B` is the entrywise
topological group isomorphism of the Levi products
\(\prod_i \mathrm{GL}_{n_i}(E') \simeq \prod_i \mathrm{GL}_{n_i}(E)\), and
`parabolicRingEquiv b hb hb' B` is the entrywise group isomorphism of the
standard upper block parabolic subgroups (an entry below the diagonal blocks
is zero exactly when its image is). The lemmas
`leviRingEquiv_symm_leviProjection` and `leviRingEquiv_symm_leviAut` say
that the inverse Levi isomorphism commutes with the Levi projections and,
when \(b \circ \sigma' = \sigma \circ b\), carries the entrywise action of
\(\sigma\) on the Levi product to that of \(\sigma'\).

## σ-discrete series

Let \(F\), \(F'\) be fields, \(E\), \(E'\) topological commutative
\(F\)-, respectively \(F'\)-algebras, \(\sigma\) and \(\sigma'\) algebra
automorphisms, and \(b : E' \simeq E\) a bicontinuous ring isomorphism with
\(b \circ \sigma' = \sigma \circ b\). No compatibility of \(b\) with the
scalar fields is needed.

- `isEmpty_equiv_smoothInduced_comp_generalLinearRingEquiv`: if \(\tau\) is
  not isomorphic to any smooth induction from the parabolic of \(B\) of a
  smooth σ-stable representation of the Levi product of \(\mathrm{GL}_n(E)\),
  then \(\tau \circ \kappa_b\) is not isomorphic to any smooth induction from
  the parabolic of \(B\) of a smooth σ'-stable representation \(\Xi\) of the
  Levi product of \(\mathrm{GL}_n(E')\). The proof moves \(\Xi\) to
  \(\Xi \circ \lambda^{-1}\) on the Levi product over \(E\) (with
  \(\lambda\) = `leviRingEquiv`). This representation is smooth and
  σ-stable. By `Induction.precomposeSmoothInducedGroupEquiv`, the induction
  of \(\Xi\) is isomorphic to the pullback along \(\kappa_b\) of the
  induction of \(\Xi \circ \lambda^{-1}\). An isomorphism
  \(\tau \circ \kappa_b \simeq \mathrm{Ind}(\Xi)\) then gives
  \(\tau \simeq \mathrm{Ind}(\Xi \circ \lambda^{-1})\) by
  `equivOfCompSurjective`. That is excluded.
- `IsSigmaDiscreteSeries.comp_generalLinearRingEquiv`: a σ-discrete series
  \(\tau\) of \(\mathrm{GL}_n(E)\) pulls back to a σ'-discrete series
  \(\tau \circ \kappa_b\) of \(\mathrm{GL}_n(E')\). Admissibility and
  irreducibility pull back by `isAdmissible_comp_continuousMulEquiv` and
  `isIrreducible_comp_continuousMulEquiv_iff`, temperedness by the lemma
  above, σ-stability by `SigmaIntertwiner.pullbackCrossBaseRingEquiv`
  (applied to \(b\)), and the non-induction clause by the previous item.

## Square-integrability

`isSquareIntegrable_comp_continuousMulEquiv`: for nonarchimedean local fields
\(F\), \(F'\) and a topological group isomorphism
\(\kappa : \mathrm{GL}_n(F') \simeq \mathrm{GL}_n(F)\),
`JacquetLanglands.IsSquareIntegrable π` implies
`JacquetLanglands.IsSquareIntegrable (π.comp κ.toMonoidHom)`. The proof is
the same change of variables on the central quotients, using
`isSquareIntegrableModCenter_comp_continuousMulEquiv`.

## Origin

These are internal changes of variables. Arthur–Clozel (1989), Ch. 1,
§6.3, use them implicitly when they realize a cyclic extension of local
fields of characteristic zero as the completion of a cyclic extension of
number fields at a place and identify the two general linear groups.
Henniart–Lemaire (2011), II.6.1, make the analogous construction with a
cyclic extension of global function fields and a place with exactly one
place above it, for local fields of positive characteristic.
