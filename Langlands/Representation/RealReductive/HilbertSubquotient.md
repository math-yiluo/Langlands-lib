# Hilbert subrepresentations and quotients attached to Harish-Chandra submodules

Module: `Langlands.Representation.RealReductive.HilbertSubquotient`, namespace
`Langlands.RealReductive` (the general constructions are in
`Langlands.RealReductive.HilbertRepresentation`).

This internal module supports the proof of the third assertion of
`Langlands.RealReductive.TraceAdditivityStatement`. Let `V` be an admissible Hilbert
representation of `G` (`IsAdmissibleLC V.action R.maximalCompact`) and `(ρ, dπ)` a
Harish-Chandra module structure on its space of smooth `K`-finite vectors
(`IsHarishChandraModuleOf`). Let `U` be a `(𝔤_ℂ, K)`-submodule. The closure `S` of `U` in `V`
is a closed `G`-invariant subspace. The module realizes the subrepresentation on `S` and the
quotient `V / S` as admissible Hilbert representations. They are joined to `V` by bounded
intertwiners forming an exact sequence. Their Harish-Chandra modules are identified with `U` and
with the quotient of the Harish-Chandra module of `V` by `U`. This is the correspondence between
closed invariant subspaces and `(𝔤_ℂ, K)`-submodules in Knapp, *Representation Theory of
Semisimple Groups* (1986), Theorem 8.9 and Corollary 8.10, printed p. 212 (PDF p. 226).

The quotient `V / S` is realized on the orthogonal complement of `S` for the inner product averaged over `K`
(`Langlands.Analysis.CompactAveragedInner`). For that inner product the elements of `K` act
unitarily. So the complement is `K`-invariant and `K` acts on it by restriction, which gives the
admissibility of the quotient. The elements of `G` outside `K` act on the complement by the
action of `V` followed by the orthogonal projection.

## Declarations

`K`-finite vectors (section `KFinite`). Let `f : V₁ → V₂` be linear and intertwine two
representations `ρ₁`, `ρ₂` on the elements of a subgroup `K`.

- `range_orbit_map`: the `K`-orbit of `f v` is the image under `f` of the `K`-orbit of `v`.
- `map_mem_kFiniteVectors_of_compact`: `f` maps `K`-finite vectors to `K`-finite vectors.
- `mem_kFiniteVectors_of_injective`: if `f` is injective and `f v` is `K`-finite, then `v` is
  `K`-finite.

Subrepresentations (namespace `HilbertRepresentation`, for a closed invariant subspace `S`, with
`hS` its closedness and `hSG` its invariance):

- `V.restrictSub S hS hSG`: the Hilbert representation on `S`, with the restricted action.
- `V.restrictSubIncl S hS hSG`: the inclusion `S → V`, with `restrictSub_action_apply` (it
  intertwines), `restrictSubIncl_injective`, `range_restrictSubIncl` (its range is `S`).
- `isAdmissibleLC_restrictSub`: admissibility passes to `restrictSub`
  (`IsAdmissibleGKModule.of_injective` applied to the inclusion).

Quotients (namespace `HilbertRepresentation`, for a subgroup `K` with compact, measurable, Borel
carrier and a probability measure `μ` on `K`):

- `V.compactRestrict K`: the action of `V` restricted to `K`. `V.averagedL K μ` is the identity
  of `V.Space` onto `AveragedSpace (V.compactRestrict K) μ`, the same space with the
  `K`-averaged inner product. `V.averagedAction K μ g` is the action of `g` transported along it.
- `V.averagedSub K μ S`: the image of `S` in the averaged space. It is closed
  (`isClosed_averagedSub`) and `G`-invariant (`averagedAction_mem`).
- `V.quotSpace K μ S`: its orthogonal complement, with `orthogonal_quotSpace` (the double
  complement is `averagedSub`).
- `proj_averagedAction`: with `P` the orthogonal projection onto `quotSpace`,
  `P (g · z) = P (g · P z)`. This makes `g ↦ P ∘ g` an action on the complement.
- `V.quotRep K μ S hS hSG`: the Hilbert representation on `quotSpace` with action
  `g ↦ P ∘ (averagedAction g)` (`quotRep_action_apply`).
- `V.quotMap K μ S hS hSG : V → quotRep`: the map `x ↦ P x`, with `x` read in the averaged
  space. It intertwines
  (`quotMap_intertwines`), is surjective (`quotMap_surjective`) and has kernel `S`
  (`quotMap_eq_zero_iff`, `ker_quotMap`).
- For `μ` left invariant: `inner_averagedAction` (the elements of `K` act unitarily on the
  averaged space), `averagedAction_mem_quotSpace` (so they preserve `quotSpace`),
  `quotRep_action_compact` (on `quotSpace` they act by restriction, without projection), and
  `averagedL_symm_quotRep_action` (the inclusion of `quotSpace` into `V` intertwines the actions
  of `K`).
- `isAdmissibleLC_quotRep`: admissibility passes to `quotRep`. The inclusion of `quotSpace` into
  `V` is injective and intertwines `K` (`IsAdmissibleGKModule.of_injective`, module
  `Langlands.Representation.Archimedean.RealGKSubmodule`).

Harish-Chandra modules (`K = R.maximalCompact` with its Haar measure `R.maximalCompactHaar`):

- `hilbertGKModule R W`: the Harish-Chandra module of a Hilbert representation `W` with its
  canonical structure (`harishChandraKAction`, `harishChandraLieAction`,
  `isHarishChandraModuleOf_harishChandra`).
- `hcIncl R V`: the inclusion of the Harish-Chandra space into `V`. `hcClosure R V U` is the
  closure in `V` of the image of `U`, closed by `isClosed_hcClosure`. It is `G`-invariant by
  `hcClosure_invariant`, from `topologicalClosure_map_invariant` (module
  `HarishChandraClosure`).
- `mem_hcClosure_iff`: a vector of the Harish-Chandra space lies in `hcClosure R V U` exactly
  when it lies in `U` (`topologicalClosure_map_comap_eq`, module
  `AdmissibleFiniteVectorsSmoothProof`).
- `subRep R V hadm h U hU` and `quotientRep R V hadm h U hU`: `restrictSub` and `quotRep` for
  `S = hcClosure R V U`, `K = R.maximalCompact`, `μ = R.maximalCompactHaar`. Both are admissible
  (`isAdmissibleLC_subRep`, `isAdmissibleLC_quotientRep`).
- `exists_intertwiner_subRep`: there is an injective `(𝔤_ℂ, K)`-intertwiner from
  `hilbertGKModule R (subRep ...)` to the Harish-Chandra module of `V` with range `U`.
- `exists_intertwiner_quotientRep`: there is a surjective `(𝔤_ℂ, K)`-intertwiner from the
  Harish-Chandra module of `V` to `hilbertGKModule R (quotientRep ...)` with kernel `U`.

## Proofs of the two intertwiner lemmas

In both cases the intertwiner is `harishChandraSpaceMap R T hT` (module
`Bridge.HarishChandraTransport`) for a bounded intertwiner `T` of Hilbert representations. It
commutes with `𝔤_ℂ` by `harishChandraSpaceMap_lie`. It commutes with `K` because
`ρ k` is the action of `k` on the Harish-Chandra space (`h.1`). The Harish-Chandra space of an
admissible representation is its space of `K`-finite vectors
(`harishChandraSpace_eq_kFiniteVectors`, module `AdmissibleKFiniteSmooth`).

- Subrepresentation: `T` is the inclusion `S → V`, so the map is injective
  (`harishChandraSpaceMap_injective`). Its range lies in `U` by `mem_hcClosure_iff`.
  Conversely, let `y ∈ U`. Then `y ∈ S`, and `y` is `K`-finite in `S` because it is `K`-finite
  in `V` (`mem_kFiniteVectors_of_injective`), so `y` is in the range.
- Quotient: `T = quotMap`. Let `y` be a `K`-finite vector of the quotient. Its image `j y` under
  the inclusion `j` of `quotSpace` into `V` is `K`-finite (`map_mem_kFiniteVectors_of_compact`,
  using `averagedL_symm_quotRep_action`). And `T (j y) = y` (`quotMap_averagedL_symm`), so the
  map is surjective. Its kernel is `U` by `quotMap_eq_zero_iff` and `mem_hcClosure_iff`.
