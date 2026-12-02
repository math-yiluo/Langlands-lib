# First cohomology of simply connected groups over number fields and real places: proof

`Langlands.GroupScheme.simplyConnectedRealPlacesCohomology` proves
`SimplyConnectedRealPlacesCohomologyStatement.{u}` of
[SimplyConnectedRealPlacesCohomologyStatement](SimplyConnectedRealPlacesCohomologyStatement.md)
for every universe `u`, with no hypotheses beyond those of the statement.

Let \(F\) be a number field and \(G\) a semisimple simply connected group over \(F\). The
theorem says that localization at the real places,
\(H^1(F, G) \to \prod_{w \text{ real}} H^1(F_w, G)\), is bijective, in the finite-cover
cocycle encoding of the statement:

1. two cocycles of \(G\) on \(\operatorname{Spec} L \to \operatorname{Spec} F\), for a finite
   separable field extension \(L/F\), whose base changes to
   \(\operatorname{Spec}(F_w \otimes_F L) \to \operatorname{Spec} F_w\) are cohomologous at
   every real place \(w\), are cohomologous;
2. every family of cocycles at the real places on these base-changed covers comes, up to
   twisting at every real place, from a global cocycle on a finite separable refinement
   \(\operatorname{Spec} L' \to \operatorname{Spec} L\) of the cover.

The module also proves `simplyConnectedRealPlacesInjectivity :
SimplyConnectedRealPlacesInjectivityStatement.{u}`, the first clause on its own.

## Source

J. S. Milne, *Algebraic Groups* (Cambridge University Press, 2017), Theorem 25.65, printed
p. 563 (source ID `milne-2017-algebraic-groups`): for a simply connected semisimple group
\(G\) over a global field \(k\), \(H^1(k, G) \simeq \prod_{v \text{ real}} H^1(k_v, G)\).
Milne derives injectivity from Theorems 25.61 and 25.64 and refers for surjectivity to
V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory* (1994), Theorem 6.6,
printed p. 286. The statement page records how the Lean statement encodes the source.

## Proof

The theorem is the pair of the two clauses below. Each clause of
`SimplyConnectedRealPlacesCohomologyStatement` is, after unfolding definitions, the
corresponding Library statement, so the terms are accepted without rewriting:
`ringTest F L` is `Over.mk (algebraBaseMap F L)`; `ξ.Cohomologous ζ` unfolds to the
existence of a cochain `f` with `ζ.toFun x y = (ξ.twist f).toFun x y` for all `x`, `y`;
`ξ.localizeReal w` is the base change of `ξ` along the counit of
`Over.mapPullbackAdj`; and `ringTestMap F e` is the morphism
\(\operatorname{Spec} e\) over \(\operatorname{Spec} F\) that the statement calls `s`.

### Injectivity

`simplyConnectedRealPlacesInjectivity` is
`simplyConnectedRealPlacesInjectivity_of_galoisHasseKernel`
([SimplyConnectedRealPlacesKernelReduction](SimplyConnectedRealPlacesKernelReduction.md))
applied to the finite-Galois Hasse kernel for simply connected groups over number fields,
`numberFieldSimplyConnectedGaloisHasseKernel_of_absolute
numberFieldAbsolutelyAlmostSimpleSimplyConnectedGaloisHasseKernel`.

- `numberFieldAbsolutelyAlmostSimpleSimplyConnectedGaloisHasseKernel`
  ([NumberFieldAbsolutelyAlmostSimpleHasseKernelProof](NumberFieldAbsolutelyAlmostSimpleHasseKernelProof.md))
  proves that, for an absolutely almost-simple simply connected group over a number field,
  a cocycle on a finite Galois field cover that is trivial at every place is trivial.
- `numberFieldSimplyConnectedGaloisHasseKernel_of_absolute`
  ([SimplyConnectedHasseAbsolute](SimplyConnectedHasseAbsolute.md)) extends this to every
  simply connected group, through Weil restriction of almost-simple groups and the finite
  product decomposition.
- `simplyConnectedRealPlacesInjectivity_of_galoisHasseKernel` first turns the real-place
  hypothesis into cohomology at every completion
  (`simplyConnectedRealToAllPlacesComparison` of
  [SimplyConnectedRealPlacesInjectivity](SimplyConnectedRealPlacesInjectivity.md)): at a
  complex place the completion is algebraically closed, so the base-changed cover has a
  section and every cocycle on it is trivial; at a finite place the completion is a
  nonarchimedean local field, where cocycles of simply connected groups vanish
  (`localSimplyConnectedCocycleVanishing`, Milne 25.61(a)). It then refines both cocycles to
  a finite Galois cover, twists the group by the first one, and applies the kernel to their
  locally trivial difference cocycle; fpqc reflection brings the cochain back to the
  original cover.

This follows Milne's route for injectivity, with the Hasse principle of Theorem 25.64 used
in its trivial-kernel form on finite Galois covers after an inner twist.

### Surjectivity

The second clause is `simplyConnectedRealPlacesSurjectivity`
([SimplyConnectedRealPlacesSurjectivityProof](SimplyConnectedRealPlacesSurjectivityProof.md)),
which proves `SimplyConnectedRealPlacesSurjectivityStatement`
([SimplyConnectedRealPlacesSurjectivity](SimplyConnectedRealPlacesSurjectivity.md)) by
reduction to maximal tori: real-place representatives in maximal tori, one global maximal
torus conjugate to them at every real place, and real-place surjectivity for tori.

## Axioms

The theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
