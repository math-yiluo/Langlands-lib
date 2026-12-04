# Reading étale monodromy from residue transitions

Let `E` be a field with an algebra map to `PadicAlgCl ℓ`, let `𝔽_E = integersResidueField ℓ E` be
its residue field (a discrete topological ring), and let `ResidueFieldCoeff ℓ E` be `𝔽_E` lifted
to the universe of the coefficient rings. For a scheme `X`, a module object `N` over the ring
object `condensedRingObj (Profinite.continuousMapRingObj 𝔽_E) X` on the pro-étale site gives a
sheaf of `ResidueFieldCoeff ℓ E`-modules `residueFieldModuleSheaf X ℓ E` applied to `N`, on which
`𝔽_E` acts through the constant global sections (`residueFieldSectionRingHom`).

The module shows how a free frame of `N` on a connected universal cover determines the monodromy
of a finite locally constant étale sheaf `B` whose pro-étale pullback is that sheaf of modules:
evaluating the frame sections at a lift of the geometric point gives a basis of the stalk of `B`,
and the matrix of a loop `g` in this basis is the overlap transition of the frame restricted to the
graph of the inverse transport of `g`. This is the familiar description of the monodromy of a
locally constant sheaf through its trivialization on a universal cover: a loop acts on the stalk
by the transition cocycle evaluated at that loop.

## Declarations

Sections over a cover (for a weakly étale `p : W ⟶ X`):

- `residueCoverSection ℓ E p N` is an additive equivalence between the maps from the regular
  module over `W` to the pullback `(CondensedRing.upperStar _ p).obj N` and the sections of the
  sheaf of residue modules of `N` over the object `ProEt.mk p` of the site. It is
  `moduleCoverSectionAddEquiv` of `ProEtaleModuleCoverSections` followed by the identification
  of the underlying abelian sheaf of the residue module sheaf
  (`residueFieldModuleSheafCompForgetIso`).
- `residueCoverSection_smul`: precomposing with multiplication by the constant section `c`
  multiplies the residue section by `c`.
- `residueCoverSection_restrict`: restricting the residue section along the endomorphism
  `coverEndomorphism p a ha` of `ProEt.mk p` (for `a : W ⟶ W` with `a ≫ p = p`) gives the residue
  section of the pulled-back map `upperStarSectionMap _ a ha N v`.
- `residueCoverCoordinates ℓ E p N b`, for a frame
  `b : Mod.finiteFree _ n ≅ (CondensedRing.upperStar _ p).obj N` with `W` connected, is the linear
  equivalence `(Fin n → ResidueFieldCoeff ℓ E) ≃ₗ` sections over `ProEt.mk p` sending `x` to
  `∑ i, x i • vᵢ`, where `vᵢ` is the residue section of the `i`-th frame map (the inclusion of the
  `i`-th summand followed by `b.hom`). `residueCoverCoordinates_single` evaluates it on the basis
  vector `Pi.single i 1`.

Frames pulled back along endomorphisms of the cover, for any commutative condensed coefficient
monoid `Λ`:

- `upperStarSectionMap_frame Λ p b a h i`: for `a : W ⟶ W` with `h : a ≫ p = p`, the pullback along
  `a` of the `i`-th frame map is the sum over `j` of multiplication by the restriction
  `restrictEnd Λ (pullback.lift a (𝟙 W) _)` of the `(j, i)` entry of the overlap transition
  `finiteFreeTransitionOnOverlap (IsPullback.of_hasPullback p p) b b`, followed by the `j`-th
  frame map pulled back along the identity.

Monodromy (for `E` finite over `ℚ_[ℓ]` inside `PadicAlgCl ℓ`, so that `𝔽_E` is finite):

- `exists_basis_galoisRep_of_residueTransitions`. Let `U` be a system of universal covers of `X`,
  `t` a geometric point, and `π` a group acting naturally on the fibre functor at `t`. Let `B` be a
  finite locally constant étale sheaf of `ResidueFieldCoeff ℓ E`-modules (`hB`), with an
  isomorphism `e` between its pro-étale pullback `comparisonUpperStar` and the residue module
  sheaf of `N`. Let `b` be a frame of `N` pulled back to the cover `U.cover t`, and suppose that
  the `(j, i)` entry of its overlap transition on `pullback (U.proj t) (U.proj t)` is
  multiplication by the section of a continuous function `s i j` to `𝔽_E` (`hs`), with
  `s i j x` equal to the `(j, i)` entry of `A (U.loop t x)` for a family of matrices `A` indexed
  by `Aut (fiber t)` (`hA`). Then the stalk of `B` at `t` has a basis in which the matrix of
  `hB.galoisRep t π g` is `A` at the image of `g` in `Aut (fiber t)`, for every `g : π`.

## Proofs

Over a connected `W`, every continuous function `W → 𝔽_E` is constant, since `𝔽_E` is discrete;
with `continuousMapCoefficientSectionRingHom_bijective` and `Mod.regularEndRingHom_bijective` this
shows that the constant residue sections give all endomorphisms of the regular module. The maps
from the regular module to the free module `Mod.finiteFree _ n` are therefore exactly the
combinations `∑ i, (constant section xᵢ) · ιᵢ`, which proves that `residueCoverCoordinates` is
bijective; its linearity is `residueCoverSection_smul`.

`residueCoverSection_smul` is `moduleCoverSection_regularEnd` of `ProEtaleModuleCoverSections`,
applied with the compatibility `sectionActRingHom_comp_upperStarForgetIso_inv_app` of the pinned
package, followed by `sectionActRingHom_comp_residueFieldModuleSheafCompForgetIso_inv_app`.
`residueCoverSection_restrict` is `moduleCoverSection_restrict` combined with the naturality of
`residueFieldModuleSheafCompForgetIso`.

`upperStarSectionMap_frame` writes the frame pulled back along `a` as the change of frame along the
graph `(a, 𝟙) : W ⟶ pullback p p` followed by the frame pulled back along `𝟙 W`
(`frameTransition_comp`, `frameTransition_congr` and `finiteFreeTransition_hom_eq` of the pinned
package), computes the entries of the pulled-back transition with `finFreeMatrix_upperStar`, and
expands the composite out of the `i`-th summand in the entries.

For the monodromy theorem, the basis is the image of the standard basis under
`residueCoverCoordinates`, the isomorphism `e`, and the evaluation `proEtaleCoverStalkEval` at the
base point `U.pt t`, which is bijective on the universal cover
(`bijective_proEtaleCoverStalkEval`). For `g : π` with image `σ` in `Aut (fiber t)`, let `a` be the
inverse of the transport `U.transport σ`. The graph `(a, 𝟙)` factors through
`UniversalCovers.graph t σ`, so the loop at each of its points is `σ`
(`UniversalCovers.loop_apply_of_eq_comp`). Hence the restricted transition entries are the
sections of the constant functions with values `A σ j i`
(`Γ_map_condensedPullbackHom_continuousMapCoefficientSectionRingHom`), that is, the constant
residue sections. With `upperStarSectionMap_frame`, `residueCoverSection_restrict` and
`residueCoverSection_smul`, the restriction of the `i`-th basis section along `a` is
`∑ j, A σ j i • (j-th basis section)`. Evaluating this restriction at the base point is evaluating
the `i`-th section at `U.pt t ≫ a` (`proEtaleCoverStalkEval_restrict`), which is the monodromy
action of `g` on its value (`proEtaleUniversalCover_eval_inverseTransport`). Reading off
coefficients (`Module.Basis.repr_sum_self`) gives the matrix.

## Implementation notes

The module removes the instances `CategoryTheory.sfbRegularAbMonoidal`,
`ModuleRingedComparison.internalPullMonoidal`, `ModuleRingedComparison.internalPullOplax` and
`InternalAbelianSheafModule.comparison_essentiallySmall`, so that the monoidal structures and the
smallness instance for `Profinite` agree with those of `ProEtaleModuleCoverSections` and of the
lemmas on module objects used here.

The pinned package states the lemmas on constant sections for the ring structure of `𝔽_E` coming
from its commutative ring structure, while the coefficient ring object here is elaborated with the
ring structure coming from its field structure. The two are definitionally equal, but the kernel
compares terms containing them by unfolding the pullback functors. The private lemmas
`moduleCoverSection_residueEnd_aux` and `restrictEnd_regularEnd_aux` therefore take the ring
structure as a variable, with a hypothesis equating it with the commutative ring form, and
substitute it, so that the lemmas of the package apply syntactically. The pulled-back frames are
written out as composites in statements rather than introduced as definitions, because the body of
a definition contains auxiliary proofs of instances that the kernel would compare by unfolding.
Several declarations raise `maxHeartbeats` (up to 2600000) and `synthInstance.maxHeartbeats`.
