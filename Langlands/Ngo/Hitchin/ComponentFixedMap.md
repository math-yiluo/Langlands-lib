# The map to the fixed torus on the marked cameral component

This module is a derived construction for Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §4.8, Corollary 4.8.1, p. 68.
There the finite type Néron model $J^\flat_a$ is the group of fixed points of
the diagonal action of $W$ on the Weil restriction of $T$ from the normalized
cameral curve, and it receives the homomorphism $J_a \to J^\flat_a$.

The notation follows `ComponentFixedNorm`. `A : SplitComponent X π F α hπ a t r L`
is a marked component of the normalized split cameral cover, and the second
subgroup `L.2` acts on it through `A.deck`. `E : UnitRestriction A.projection.left J`
is a restricted unit group and `U : PowerCoordinates J K I` presents `K` as a
power of `J`. `b` is a basis of cocharacters and `Q : PowerCoordinates K V L.2`.
The fixed group `Q.fixedGroup (A.fixedAction δ E U b)` is the kernel of the
coboundary of the induced action `A.fixedAction δ E U b` of `L.2` on `K`. It is
the model of the fixed points of the corollary on the marked component.

Let `ev : TorusEvaluation X π P J₀ M a` be an evaluation of the specialized
group in all frames (module `TorusEvaluation`) that respects deck translations
(`hev : ev.RespectsDeck δ F α hπ`).

- `fixedMap δ E U b Q hev : centralizer X J₀ a ⟶ Q.fixedGroup (A.fixedAction δ E U b)`
  is the factorization of `E.evaluationMap A.toSplit U ev χ` through the
  kernel of the coboundary. Here `χ i = R.toPerfPair.symm (b.coord i)` are the
  coordinate characters of `b`. The map factors because it is invariant under
  the action, by `PowerCoordinates.comp_coboundary_eq_zero`. Invariance is
  `UnitRestriction.evaluationMap_act` for `iG = L.2.subtype`, the action
  `A.deck` and the intertwining law `A.deck_comm`.
- `fixedMap_inclusion`: the composite with `Q.fixedInclusion` is the map
  `E.evaluationMap A.toSplit U ev χ` into `K`.
- `isChartMap_fixedMap`: if moreover `ev.Extends T₀` for a regular torus chart
  `T₀`, then `E.IsChartMap (R := R) A.toSplit U b T₀ (fixedMap ≫ Q.fixedInclusion)`.
  By `fixedMap_inclusion` this is `UnitRestriction.isChartMap_evaluationMap`.
  It is the hypothesis `hc` of `fixedNorm_comparison`,
  `computes_of_fixedNorm` and `exists_of_fixedNorm` in `ComponentFixedNorm`
  for the common model `B' = Q.fixedGroup (A.fixedAction δ E U b)`.

This file takes the evaluation and its two properties as hypotheses. It does
not construct an evaluation for the twisted regular centralizer. It also does
not prove that the fixed map is an isomorphism over the regular open, nor
compare it with the local map on completed discs.
