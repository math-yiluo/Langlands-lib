# Lattice points of chambers and refinement of a face by a chamber of its Levi

This module works in a finite-dimensional real inner product space `E`, with a
finite set of roots `R : Finset E` and a subspace `a : Submodule ℝ E`, using the
chamber vocabulary of the module `Langlands.LinearAlgebra.GMFamilies`
(imported through `Langlands.LinearAlgebra.GMFamiliesRoots`):
`restrictedRoot a α` is the orthogonal projection of `α` to `a`;
`IsRegular R a h` says `h ∈ a` and `⟪α, h⟫ ≠ 0` for every `α ∈ R` whose
restriction to `a` is nonzero; `posSet R h` is the set of `α ∈ R` with
`0 < ⟪α, h⟫`; `parabolics R a` is the set of the `posSet R h` for regular `h`
(`mem_parabolics_iff`); and `leviRoots R S` is the set of `r ∈ R` with neither
`r` nor `-r` in `S`.

These are elementary facts about chambers of a finite set of vectors, as used for
the chambers and faces of the real vector space `a_M` attached to a Levi
subgroup (Arthur's `(G, M)`-families; Waldspurger, *Endoscopie et changement de
caractéristique : intégrales orbitales pondérées*, Ann. Inst. Fourier 59
(2009), §4.4). The module proves the following, in namespace
`Langlands.GMFamily`.

## Results

- `inner_eq_zero_of_restrictedRoot_eq_zero`: if the restriction of `α` to `a`
  is zero, then `⟪α, x⟫ = 0` for every `x ∈ a` (the orthogonal projection is
  self-adjoint).
- `exists_mem_addSubgroup_of_isOpen` (lattice points of open cones): if an
  open set `U ⊆ E` stable under multiplication by positive integers contains a
  point `h` of the real span of an additive subgroup `Λ`, then `U` contains a
  point of `Λ`. The proof writes `h` as a real combination `∑ cᵢ gᵢ` of
  elements of `Λ`, approximates the coefficients by rationals inside the open
  preimage of `U` (density of `ℚ` in `ℝ`, `DenseRange.piMap`), and clears the
  denominators by the product `D` of the denominators: `D • ∑ qᵢ gᵢ` is an
  integral combination of the `gᵢ`, hence in `Λ`, and lies in `U` by the cone
  property. This lemma does not need `E` finite-dimensional.
- `exists_mem_addSubgroup_of_mem_parabolics` (lattice points of chambers): let
  `Λ ⊆ a` be an additive subgroup whose real span contains `a`. Every
  `S ∈ parabolics R a` is `posSet R x` for some `x ∈ Λ` regular in `a`. Writing
  `S = posSet R h` with `h` regular, the proof applies the previous lemma to the
  open cone of points `x` with `⟪α, h⟫ ⟪α, x⟫ > 0` for all `α ∈ R` with
  `⟪α, h⟫ ≠ 0`. Roots with `⟪α, h⟫ = 0` have zero restriction to `a` (by
  regularity of `h`), hence vanish at `x ∈ a` by the first lemma; so `x` has the
  same sign pattern as `h` on all of `R`.
- `mem_leviRoots_posSet_of_neg`: if `R` is stable under negation, then
  `r ∈ leviRoots R (posSet R q)` if and only if `r ∈ R` and `⟪r, q⟫ = 0`. This
  holds for every `q : E`, and does not need `E` finite-dimensional.
- `exists_regular_add_nsmul` (refinement of a face by a chamber of its Levi):
  let `R` be stable under negation, `q ∈ a`, and `h` regular in `a` for the
  roots `leviRoots R (posSet R q)`. Then there is `N : ℕ` such that for every
  `n ≥ N` the point `h + n • q` is regular in `a` for `R`, and

  `posSet R (h + n • q) = posSet R q ∪ posSet (leviRoots R (posSet R q)) h`.

  The proof takes `N` larger than `∑_{α ∈ R} |⟪α, h⟫| / |⟪α, q⟫|`. For
  `⟪α, q⟫ ≠ 0` the term `n ⟪α, q⟫` then dominates, so `⟪α, h + n q⟫` is
  nonzero with the sign of `⟪α, q⟫` (the private lemma `sign_add_mul`). For
  `⟪α, q⟫ = 0` the pairing is `⟪α, h⟫`, and `α` is a Levi root by
  `mem_leviRoots_posSet_of_neg`, so the regularity of `h` for the Levi roots
  controls it.
