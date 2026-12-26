# Proof of the two geometric level differences of Proposition 10.3

The module `Langlands.Stabilization.Geometric.LeviLevelComparisonProof`
proves the following theorem.

```lean
theorem leviLevelComparison : LeviLevelComparisonStatement.{u,v,w,r,s}
```

This is the comparison of forms in the proof of Proposition 10.3 in
J. Arthur, *A stable trace formula I. General expansions*, §10, pp. 138–141
of the 2002 author manuscript (`arthur-stable-trace-formula-I`).
The module `Langlands.Stabilization.Geometric.LeviLevelComparison` states
the comparison. Its proof uses four theorems from other modules.

* `leviLevelTransfer` (module `LeviLevelTransferProof`), which proves
  `LeviLevelTransferStatement`;
* `leviLevelRows` (module `LeviLevelRowsProof`), which proves
  `LeviLevelRowsStatement`;
* the first part of `geometricLeviExpansion` (module
  `GeometricLeviExpansionProof`), which is `LeviComparisonFormula`;
* `coefficientRecursion` (module `CoefficientRecursionProof`), which proves
  `CoefficientRecursionStatement`.

Fix the premise `H : EndoscopicLevelFormsStatement`, which is
`LevelFormsStatement ∧ AuxiliaryPairingStatement`, the data `X`, `W`, `t`,
`f`, `sM`, `hM` of the statement and `B : X.GapData W t f sM`. Write
$a_j$ for `W.ratio j` and $\varepsilon(G)$ for 1 if $G$ is quasi-split and 0
otherwise.

## Auxiliary lemmas

* `CoefficientCase.Enlargement.quasi_row`. Let `Y` be an enlargement whose
  group is quasi-split and which satisfies `Y.C.EllipticInputs`. Then
  `Y.row rM e = Y.I.leviEndoscopicCoefficient Y.C rM e`. Both sides are sums
  over unramified classes $k$ of a coefficient at the product $\gamma k$
  times $r_M(k)$. The left side uses the ordinary coefficient
  $a_{\rm ell}$ and the classes `Y.P.ellipticClasses`. The right side uses
  $a^E_{\rm ell}$ and the classes `Y.I.endoscopicEllipticClasses Y.C`. The
  quasi-split part of `coefficientRecursion` in the elliptic range gives
  $a^E_{\rm ell} = a_{\rm ell}$. The two sums are compared term by term as
  sums of indicator functions. If $a_{\rm ell}(\gamma k) = 0$ both terms
  vanish. Otherwise the first condition of `EllipticInputs` puts
  $\gamma k$ in $\Gamma_{\rm ell}$, and so $k$ lies in `Y.P.ellipticClasses`
  by the product rule `pair_eq`. The inclusion
  $\Gamma_{\rm ell} \subseteq \Gamma^E_{\rm ell}$ from
  `coefficientRecursion` puts $k$ in the endoscopic elliptic classes. Both
  indicators are then 1 and the terms agree.
* `CoefficientCase.Enlargement.LevelTransfers.subtract`. For
  `B : Y.LevelTransfers u f`,
  `Y.endoscopicGap u f - ε(G) · Y.stableGap u h f` equals
  `∑ᶠ e, ι(G, G'_e) * B.gap e`. This is the third part of
  `LevelFormsStatement` (equation (10.12)). The `AuxiliaryPairing` that it
  requires comes from `AuxiliaryPairingStatement` applied to the fields of
  `B`.
* `OrbitalLevis.Level.GapData.compare`. The fields of `B` give a
  `LeviComparison` for the weights $\iota(G, G'_e)$, the differences
  `B.transfers.gap`, the ratios $a_j$, the rows `levelRows` and the stable
  values `levelStable` at each proper Levi. Its fields `formula` and
  `vanishing` are the first part of `leviLevelTransfer B.system`, applied to
  `B.C` and `B.products`.
* `OrbitalLevis.Level.GapData.quasi_gap`. If $G$ and every proper Levi are
  quasi-split, then `X.full.endoscopicGap X.unit f = X.endoscopicProper W t`.
  The first part of `LevelFormsStatement` replaces the endoscopic difference
  by the invariant one. `B.invariant` identifies the invariant difference
  with `invariantProper`. That sum equals `endoscopicProper` term by term by
  `quasi_row` at each proper Levi, whose elliptic inputs are the field
  `elliptic` of `B.localData j`.

## The main proof

1. At each proper Levi $j$ the second part of `leviLevelTransfer` turns
   `B.localData j` into `LeviLevelInputs`, and `leviLevelRows` applies. It
   gives (i) the support condition of the rows, (ii) finite support of the
   endoscopic summands, (iii) the identification of the row sum with
   `∑ᶠ e, leviEndoscopicCoefficient … e * invariant e (t j)`, and (iv) the
   stable statement for quasi-split ambient groups.
2. `LeviComparisonFormula` applied to `compare` and (i) gives finite
   support of the stable row terms when $G$ is quasi-split. It also gives
   $\sum_e \iota(G, G'_e)\,{\rm gap}(e) = \sum_j a_j\,{\rm sum}_j -
   \varepsilon(G) \sum_j a_j\,{\rm evaluate}_j$. By (iii) the first sum on
   the right is `endoscopicProper`. By `subtract` the left side is
   `endoscopicGap - ε(G) · stableGap`.
3. The first conclusion of the statement is (ii).
4. The endoscopic identity. If $G$ is quasi-split it is `quasi_gap`, with
   the quasi-split proper Levis from `hM`. Otherwise $\varepsilon(G) = 0$ and
   the identity of step 2 is the endoscopic identity.
5. The stable identity. Let $G$ be quasi-split. Statement (iv), with
   `hM h j`, `sM j`, `B.large h j` and the finiteness of step 2, gives
   finite support of the stable summands at each $j$ and identifies
   ${\rm evaluate}_j$ with
   `∑ᶠ d, leviStableCoefficient … d * endoscopic d (t j)`. Substituting
   `quasi_gap` into the identity of step 2 gives
   `endoscopicProper - stableGap = endoscopicProper - ∑ᶠ j, a_j * evaluate_j`.
   Cancelling `endoscopicProper` gives `stableGap = stableProper`.
