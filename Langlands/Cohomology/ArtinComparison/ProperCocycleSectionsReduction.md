# Proper GAGA for cocycle sections, assuming Chow's theorem for compact immersions

`ProperAlgebraicCocycleSectionsStatement` says: let `R` be smooth and proper over
`Spec ℂ`, covered by Zariski opens `U a` (any index type `ι`), with matrices
`g a b` of regular functions on `U a ⊓ U b`, indexed by finite types `κ a`,
forming a regular matrix cocycle (`IsRegularMatrixCocycle`). Then every family
of holomorphic coordinate vectors `v a` on the complex points of `U a` that
satisfies `v a = g a b * v b` on the complex points of `U a ⊓ U b`
(`IsHolomorphicCocycleSection`) consists of analytifications of regular
functions `w a k` on `U a`.

This module proves that statement **under the hypothesis**
`CompactImmersionZariskiClosedStatement`: an injective holomorphic immersion of
a compact complex manifold into the complex points of a smooth, separated,
quasi-compact complex scheme has Zariski-closed image. The main theorem is

- `properAlgebraicCocycleSections_of_compactImmersion (hC :
  CompactImmersionZariskiClosedStatement) :
  ProperAlgebraicCocycleSectionsStatement`.

## Auxiliary results

- `exists_app_eq_of_pairwise_disjoint`: let `W c` be pairwise disjoint opens of a
  scheme `X` with `⨆ c, W c = ⊤`, let `V` be an open of `X`, and let `s c` be a
  regular function on the open `(W c).ι ⁻¹ᵁ V` of the open subscheme `W c`. Then
  there is a regular function `w` on `V` with `(W c).ι.app V w = s c` for every
  `c`.

  Proof. The section `s c` is a section of the structure sheaf of `X` over
  `(W c).ι ''ᵁ (W c).ι ⁻¹ᵁ V = W c ⊓ V`, and `(W c).ι.app V` is restriction to
  this open (`Scheme.Opens.ι_app`). These opens cover `V`. The family is
  compatible: for `c = d` both restrictions are the same map, and for `c ≠ d` the
  overlap is empty, where the ring of sections is terminal, hence has at most
  one element (`isTerminalOfEqEmpty`, `CommRingCat.subsingleton_of_isTerminal`).
  The sheaf condition (`existsUnique_gluing'`) gives `w`.

- `exists_complexPoint_openOverι`: a complex point `y` of `R` lying in
  `complexZariskiOpen R W` is the image of a complex point of the open
  subscheme `openOver ℂ R W` under the map induced by its inclusion. Proof: the
  morphism `Spec ℂ ⟶ R.left` of `y` sends the closed point into `W`, hence has
  image in `W` (`range_subset_open_iff_closedPoint`), so it factors through the
  open immersion `W.ι` (`IsOpenImmersion.lift`); the factorization is again a
  morphism over `Spec ℂ`.

- `componentOver R c` is the connected component `componentOpen R.left c` of a
  locally noetherian scheme `R` over `Spec ℂ`, as an open subscheme over
  `Spec ℂ`, and `componentOverι R c` is its inclusion. If `R` is proper over
  `Spec ℂ`, so is the component (`isProper_componentOver`): its inclusion is a
  closed immersion, because a connected component is closed, and closed
  immersions are proper. If `R` is smooth over `Spec ℂ`, so is the component
  (`smooth_componentOver`), the component is integral
  (`isIntegral_componentOver`, from `isIntegral_of_smooth` for a connected
  locally noetherian scheme smooth over a field), and it is smooth of some pure
  relative dimension (`exists_smoothOfRelativeDimension_componentOver`, from
  `smoothConnectedRelativeDimension`).

## The integral case

`exists_regular_of_isIntegral hC R hR hU hg hv`: assume `hC`, and let `R` be
integral, proper, and smooth of pure relative dimension `n` over `Spec ℂ`. Then
for a Zariski cover `U`, a regular matrix cocycle `g` and holomorphic coordinate
vectors `v` satisfying the holomorphic cocycle law there are regular functions
`w a k` on `U a` with `complexAnalytification R (U a) (w a k) = v a k`.

Proof. Since `R.left` is irreducible, any two nonempty opens meet
(`nonempty_preirreducible_inter`), so by
`card_eq_card_of_isRegularMatrixCocycle` all nonempty members of the cover
carry the same number `r` of coordinates (if all members are empty, any `r`
works). Then the total space of the affine bundle of `g` is smooth of pure
relative dimension `r + n` over `Spec ℂ`
(`smoothOfRelativeDimension_totalOver`). Its projection to `R` is affine and
smooth, hence separated, quasi-compact and locally of finite type. The section
`pointSection` of complex points, built from `v`, lies over the identity
(`pointSection_projection`) and is analytic for the manifold structures
(`contMDiff_pointSection`). The graph method
(`exists_algebraic_section_of_compactImmersion`, which uses `hC`) gives an
algebraic section `σ` of the projection through these points, and
`exists_regular_of_section` turns its chart coordinates into the required
regular functions.

## The general case

Let `R` be smooth and proper over `Spec ℂ`. It is locally noetherian, being
locally of finite type over a field. For each connected component `c`, put
`C = componentOver R c` and `p = componentOverι R c`. The component is
integral, proper and smooth of some pure relative dimension. The pulled-back
data (`CocyclePullback.cover p U`, `CocyclePullback.matrix p g`,
`CocyclePullback.vector p v`) form a Zariski cover, a regular matrix cocycle and
a holomorphic cocycle section on `C`, so the integral case gives regular
functions `w' c a k` on `p⁻¹(U a)` whose analytifications are the pulled-back
coordinate functions. The components are pairwise disjoint and cover `R`
(`componentOpen_disjoint`, `componentOpen_iSup`), so the gluing lemma gives
regular functions `w a k` on `U a` with `(componentOpen R.left c).ι.app (U a)
(w a k) = w' c a k` for every `c`.

To compare `complexAnalytification R (U a) (w a k)` with `v a k` at a complex
point `y` of `U a`, take the component `c` containing the image of the closed
point of `y`, and a complex point `y'` of the component mapping to `y`
(`exists_complexPoint_openOverι`). The value of `w a k` at `y` equals the value
of its pullback `p.left.app (U a) (w a k) = w' c a k` at `y'`
(`complexLocalValue_map`), which is the value of the pulled-back coordinate
function at `y'`, that is, the value of `v a k` at `y`.

## Provenance

The statement is the comparison of global sections of an algebraic vector
bundle in proper GAGA (SGA 1, Exposé XII, Corollaire 4.3, from Serre,
*Géométrie algébrique et géométrie analytique* (1956)). The proof follows
Serre's graph method for sections (GAGA §19, Propositions 14–15). The section
is regarded as a holomorphic section of the total space of the vector bundle.
By Chow's theorem, used here in the form `CompactImmersionZariskiClosedStatement`,
its compact graph is algebraic. The reduction to connected components is the
standard one. The Lean proof routes the graph argument through
`exists_algebraic_section_of_compactImmersion`.
