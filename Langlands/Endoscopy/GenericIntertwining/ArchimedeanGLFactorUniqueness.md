# Invariance and uniqueness of Langlands parameters of Hilbert representations of `GL_n`

The module `Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactorParameters` defines when
a list of Weil-group blocks is a Langlands parameter of a Hilbert representation `τ` of
`GL_n(ℝ)` or `GL_n(ℂ)` (`IsRealHilbertParameter`, `IsComplexHilbertParameter`): `τ` is
infinitesimally equivalent to an irreducible admissible `Block F n` with that parameter in the
Library's archimedean correspondence for general linear groups. The predicate quantifies over
blocks. This module shows that it does not depend on the choice of block or on `τ` beyond its
equivalence class, and that a bounded parameter is unique up to order. This is what makes the
Weil parameters $\phi_{\tau_i}$ of the general linear factors of a Levi subgroup
(Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504, §2.5) well defined up to
reordering. The module defines one predicate, `IsBlockGKEquiv`, and proves everything else
it states.

## Transport of infinitesimal equivalence

Let `π : G →* (E →L[ℂ] E)` and `π' : G →* (E' →L[ℂ] E')` be representations by bounded
operators of a group `G` with charts modelled by `I`, and `K` a subgroup.

* `map_mem_kFiniteSmoothVectors`: a bounded linear map `L : E →L[ℂ] E'` with
  `L (π g v) = π' g (L v)` maps smooth `K`-finite vectors of `π` to smooth `K`-finite vectors
  of `π'`. Smoothness is the Library's `SmoothIntertwiner.isSmoothVector_map`. The span of
  the `K`-orbit of `L v` is the image under `L` of the span of the `K`-orbit of `v`, hence
  finite-dimensional.
* `isInfinitesimallyEquivalent_of_equiv`: if `L : E ≃L[ℂ] E'` intertwines `π` and `π'`, then
  `IsInfinitesimallyEquivalent I π K V` implies `IsInfinitesimallyEquivalent I π' K V` for
  every space of functions `V`. The proof restricts `L` to a linear isomorphism of the smooth
  `K`-finite vectors (`LinearEquiv.ofSubmodules`, using the previous item for `L` and for
  `L⁻¹`) and composes its inverse with the given isomorphism. Compatibility with `K` uses
  `L⁻¹ (π' k w) = π k (L⁻¹ w)`. Compatibility with the derived action uses the Library's
  chain rule `SmoothIntertwiner.lieDerivative_map`:
  `dπ'(X) (L v) = L (dπ(X) v)` for smooth `v`.

## Blocks infinitesimally equivalent to one representation

For `F` with `[RCLike F]` and blocks `b b' : Block F n`:

* `IsBlockGKEquiv T`, for a linear isomorphism `T : b.KFinite ≃ₗ[ℂ] b'.KFinite` of the
  `K`-finite functions: `T` is an isomorphism of `(𝔤, K)`-modules, that is
  `T (b.gkRep k f) = b'.gkRep k (T f)` for `k` in the unitary group and
  `T (b.gkLie (1 ⊗ X) f) = b'.gkLie (1 ⊗ X) (T f)` for real directions `X`.
* `exists_blockEquiv`: if a representation `π` of `GL_n(F)` is infinitesimally equivalent,
  for `K = unitaryCompact F n`, to both `b.space` and `b'.space`, there is `T` with
  `IsBlockGKEquiv T`. It is `e' ∘ e⁻¹` for the two given isomorphisms `e`, `e'`. The `(𝔤, K)`-actions of a block are
  right translation and right differentiation (`kFiniteRep_apply_coe`,
  `kFiniteLie_one_tmul_apply_coe`), and an element `k` of the unitary group acts through
  `Unitary.toUnits k ∈ unitaryCompact F n`.
* `isRealLanglandsParameter_of_blockEquiv` and `isComplexLanglandsParameter_of_blockEquiv`:
  a Langlands parameter of `b` is a Langlands parameter of `b'` when `IsBlockGKEquiv T`. The
  rank, order and weight conditions do not involve the block; the nonzero standard
  intertwiner `A` into `b` gives the nonzero standard intertwiner `T ∘ A` into `b'`.

## Hilbert parameters

For Hilbert representations `τ` of `GL_n(ℝ)` or `GL_n(ℂ)`:

* `IsRealHilbertParameter.of_isEquivalent`, `IsComplexHilbertParameter.of_isEquivalent`: if
  `τ` and `τ'` are equivalent (`HilbertRepresentation.IsEquivalent`, a bounded linear
  equivalence intertwining the actions, the two Hilbert spaces possibly in different
  universes), every Langlands parameter of `τ` is one of `τ'`.
* `IsRealHilbertParameter.perm`: if `ds` and `es` are Langlands parameters of `τ` and
  `IsBoundedReal ds`, then `ds` is a permutation of `es`. The block of `es` is transported
  to the block of `ds` by `exists_blockEquiv`, and the Library's
  `realLanglandsParameter_perm_of_tempered` gives the permutation.
* `IsComplexHilbertParameter.perm`: two Langlands parameters of `τ` are permutations of each
  other, by the Library's `complexLanglandsParameter_perm`. No boundedness is needed.
* `IsBoundedReal.of_perm`, `IsBoundedComplex.of_perm`: boundedness is invariant under
  permutation.
* `IsRealHilbertParameter.isBoundedReal`, `IsComplexHilbertParameter.isBoundedComplex`: if `τ`
  has a bounded Langlands parameter, all its Langlands parameters are bounded.

Together with `TemperedGLParameterStatement`, these results say that a unitary irreducible
tempered Hilbert representation of `GL_n(F)` has a bounded Langlands parameter that is unique
up to order and depends only on the equivalence class of the representation. The module
proves the uniqueness and the invariance; the existence is the content of the statement.
