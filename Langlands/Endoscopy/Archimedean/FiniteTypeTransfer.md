# Spectral projection and simultaneous compact type control

`CompactTransfer.FiniteTypeTransferStatement` is a conditional form of the
compact type argument of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, IV.3.3–5, pp. 460–464. It treats a finite family
of components and a finite family of data. A singleton in each role gives
the case of one transfer. The component index models the real K-space.
Compact types are tagged by that index, so the bound on the left and right
translations concerns each component's own compact group.

## Hypotheses

* `TraceModel` specifies a linear trace transform with image the Weyl
  invariants in a product of Paley–Wiener spaces over finitely many Levi
  indices, as motivated by IV.1.4, p. 433. Each evaluation after Weyl
  transport belongs to the span of evaluations against joint
  eigendistributions of the same ambient spectral type.
* On the inducing spectrum it assumes `Interpolation`, including finite
  occurrence, finite lower sets, triangularity of lowest types and a lift
  on each individual block. These are inputs to the induction motivated
  by Delorme–Mezo, *A twisted invariant Paley–Wiener theorem for real
  reductive groups*, §7, pp. 364–367. `SupportLink` compares nonvanishing
  in the inducing and Levi coordinates by a relation finite in both directions.
* `StableModel` supplies an ordinary auxiliary model and injective stable
  coordinates on the quotient. A stable coordinate vanishes if all ordinary
  coordinates of its type vanish, as in the projection of IV.2.9, p. 456.
* `ParameterMap` identifies the parameter sets equivariantly for a subgroup
  of a finite ambient group. For each datum and stable coordinate, its
  pullback by transfer must lie in `eigenSpan` for the induced ambient
  orbit. The span allows sums across components, changes of elliptic
  basis and zero contributions, including those of irrelevant Levi subgroups.

## Conclusions

For every finite set of ambient orbits and every source test, a single
source test realizes the indicated projection of each component's full
Paley–Wiener family. Its transfers have precisely the original stable
coordinates over that set and zero elsewhere. This gives the projection
identity underlying IV.3.4 (5).

`Control` gives preservation of compact finiteness, a uniform forward
bound for each prescribed source bound, and a uniform reverse bound on
the simultaneous image. In the reverse direction the original family
of transfers must already come from one test. The new representative
has the same transfers for all data at once.

The statement leaves the real-group trace models, interpolation and
character identities as hypotheses. In particular it does not deduce
the inputs for general twisting or an auxiliary central character
from Delorme–Mezo.
