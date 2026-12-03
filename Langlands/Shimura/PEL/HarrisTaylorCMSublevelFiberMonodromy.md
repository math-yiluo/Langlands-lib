# Monodromy fixing a sublevel frame orbit fixes a point of the level cover

The module works with the Library's represented Harris CM levels: for each
small CM level `U`, `R U` is a `CMLevelRepresentation` whose base scheme
represents the CM level moduli problem, and `representedCMBaseTower R` is the
tower of these bases, with forgetting maps between levels. On a connected
component `c` of the base at level `U`, the Library chooses a geometric point
`x̄` (`cmUniversalComponentPoint`) and a representative of the universal
class (`cmUniversalRepresentative`): a polarized abelian scheme with action
together with a `π₁`-fixed `U`-orbit of Harris adelic frames at `x̄`.

## Main result

`exists_fiber_fixed_of_sublevelOrbit_fixed`: let `V ≤ U` be a smaller small
level such that the forgetting map `π` from level `V` to level `U` is finite
étale. Let `η` be a frame at `x̄` whose `U`-orbit is the representative's
level structure, and let `σ ∈ π₁(component, x̄)` fix the `V`-orbit of `η`.
Then the image of `σ` in `π₁` of the whole level-`U` base (under the
component inclusion) fixes some point of the geometric fibre of `π` over
`x̄`.

## Proof

1. The geometric fibre at `x̄` of `Tate.weilAdelicFrameOrbitCover` is
   equivariantly identified with the monodromy orbit of the chosen `V`-orbit
   of `η` among the `V`-orbits refining its `U`-orbit
   (`weilAdelicFrameOrbitCoverFiberEquiv` and its `_smul` and `_point`
   lemmas). Its distinguished point `y₀`, corresponding to the `V`-orbit of
   `η`, is therefore fixed by `σ`.
2. Let `Z` be the connected component of the orbit cover through `y₀`; it is
   a finite étale cover of the component (connected components of a locally
   Noetherian scheme are open and closed, `componentι_isClosedImmersion`).
   The point `z₀` of `Z` above `y₀` is fixed by `σ`, since the inclusion of
   `Z` is a monomorphism compatible with monodromy. Hence `σ` is the image of
   an element `σ'` of `π₁(Z, z₀)` (`stabilizerLift` and
   `fundamentalGroupMap_stabilizerLift`).
3. `Z` is a connected admissible CM base `T` over the component. Every
   element of `π₁(T, z₀)` fixes the `V`-orbit of `η`, because `z₀` lies over
   `y₀` (`fundamentalGroupMap_smul_eq_of_factor` and
   `weilAdelicFrameOrbitCoverPoint_smul_eq`). By the Library's
   `unpointedClassTowerPullback_exists_sublevel_of_point`, the pullback of the
   universal class to `T` lifts to a class `w` at level `V`.
4. By representability at level `V` (`(R V).represents`, after the
   identification `disconnectedClassTowerConnectedIso` of classes on a
   connected base), `w` is represented by a morphism `b'` from `T` to the
   level-`V` base. Composing with the forgetting map gives the morphism from
   `T` to the level-`U` base classifying the pullback of the universal class.
   This is the map from `T` to the level-`U` component via the orbit cover,
   followed by the component inclusion
   (injectivity of representability, `representedCMBaseTower_map_classes`,
   `cmUniversalClass_pullback_component` and `componentHomTo_unique`).
5. The point `y` of the fibre of `π` is `z₀` followed by `b'`. Since `y`
   factors through `T` and `σ` is the image of `σ' ∈ π₁(T, z₀)`, the image of
   `σ` fixes `y` (`fundamentalGroupMap_comp` and
   `fundamentalGroupMap_smul_eq_of_factor`).

## Origin

Kottwitz describes level structures as monodromy-invariant orbits of frames
and constructs the level-change cover by forgetting the finer orbit in
*Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
(1992), §§5–6, printed pp. 390–393
(`kottwitz-1992-points-shimura-finite-fields`). The lemma uses the orbit cover
of one chosen refinement and representability to obtain a point of the
level-change cover in the Harris tower.
