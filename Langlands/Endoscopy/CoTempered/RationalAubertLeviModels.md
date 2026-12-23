# Opposite induction on a concrete model of the Levi

The connected induction comparison of AGIKMS, arXiv:2410.13504v3,
Theorem B.2.3(5), is used in §B.3 with specific realizations of the
representations on both groups. This module derives a comparison in those
coordinates from `RationalAubertOppositeInductionStatement`.

Let `P` be `OppositeParabolicData` for the rational realization `R` of
the ambient group \(G\). The coefficient group \(Z\) comes with a topological
group isomorphism \(e:P.M\to Z\) from the concrete Levi subgroup. Give
\(Z\) the rational realization `P.realizeLevi e`, with the root order of
the induced Levi chart. All the actions below are on the full subcategories
of finite-length complex smooth representations.

* `pullLeviAction` restricts pullback along \(e\) to these subcategories.
  Following it by normalized induction from either parabolic gives
  `realizedInductionAction` and `realizedOppositeInductionAction`. Write
  \(I_e,J_e\) for these two functors.
* `leviActionTransport` lifts `leviTransport` to the subcategories by taking
  the underlying components and using fullness. This identifies the dual
  after pullback with pullback after the dual \(D_Z\) on \(Z\).
* `realizedOppositeInductionIso` first applies `oppositeInductionActionIso`
  to the pulled-back coefficients, then applies opposite induction to the
  Levi comparison. This gives \(D_G I_e\cong J_e D_Z\), naturally for all
  finite-length coefficients, with no choice of a support rank.

For the map in the proof of Corollary B.3.3, assume the chosen pairs
\((X,\tau_w)\) and \((Y,\tau)\) satisfy `IsAubertDual` in the realization
of \(Z\). The isomorphisms furnished by `aubertActionIso` identify
\(D_Z X,D_Z Y\) with \(\tau_w,\tau\). If \(E\) is induced from \(f:X\to Y\)
in the given models, `dualMap_realizedOppositeInduction` applies the
calculation of `AubertInductionModels` with these identifications. The
result is `AubertPiece.dualE` for induction \(J_e\), with the specified
ambient target isomorphism \(\iota_Z\) and the factor \(\mu\) defined by
`inducedDualTargetIso`. It does not compare analytic normalizations.
