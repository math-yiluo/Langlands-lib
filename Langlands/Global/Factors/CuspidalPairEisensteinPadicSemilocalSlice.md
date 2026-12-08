# Levi slices of a cuspidal-pair section at finitely many finite places

The module `Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalSlice` extends the
one-place construction of `Langlands.Global.Factors.CuspidalPairEisensteinPadicLocalSlice` from a
single finite place to a finite set `S` of finite places. Its declarations live in the namespace
`Langlands.Global.CuspidalPairEisenstein.Semilocal`.

## Matrices supported at finitely many places

For a finite set `S` of finite places and a family `x v ∈ GL_n(F_v)` indexed by `v ∈ S`,
`finiteAt F n S x` is the finite adelic matrix with component `x v` at each `v ∈ S` and the
identity at every other finite place; it is assembled with
`FiniteAdelicGL.fromRestrictedProduct`. Its image in the full adelic group is `semilocalAt F n S x`,
whose archimedean component is the identity. The module proves:

- `comp_semilocalAt`, `comp_semilocalAt_of_notMem`, `infinite_semilocalAt`: the local components
  are `x v` at `v ∈ S`, the identity at finite places outside `S`, and the identity at the
  archimedean places;
- `semilocalAt_mul`, `semilocalAt_one`: `semilocalAt F n S` is multiplicative;
- `semilocalAt_mulSingle`: a family supported at one place `v` gives the local insertion
  `adelicAt F n v`;
- `semilocalAt_update_mul_left`, `semilocalAt_update_mul_right`: changing the family at one place
  `v` by left or right multiplication with `p` multiplies the adelic matrix on that side by
  `adelicAt F n v p`;
- `semilocalAt_mem_standardCompact`: integral families give elements of the standard compact
  subgroup;
- `commute_semilocalAt`: an adelic matrix with identity components at the places of `S` commutes
  with every `semilocalAt F n S x`.

`blockSemilocal r t S y` is the same matrix of size `r + t + 2` for a family
`y v ∈ GL_((r+1)+(t+1))(F_v)`, reindexed through `blockEquiv r t`; its lemmas
`comp_blockSemilocal`, `blockSemilocal_mul`, `blockSemilocal_update_mul_left`,
`blockSemilocal_update_mul_right` and `blockSemilocal_mem_standardCompact` restate the above, with
`blockAt F r t v` in place of `adelicAt`.

`exists_parabolic_compact_away_finset` says: an adelic matrix `h` with identity components at all
places of `S` is a product `p k` of an element `p` of the adelic parabolic subgroup of block shape
`(r + 1, t + 1)` and an element `k` of the standard compact subgroup, both with identity
components at all places of `S`. The proof is by induction on `S`: starting from the adelic
Iwasawa decomposition, the component at a new place `a` is removed from both factors by right
multiplication with the inverse of its local insertion at `a`; this keeps `p` parabolic and `k`
compact, leaves the components at the other places unchanged, and does not change the product
because `h` has identity component at `a`.

## Represented slices

Let `C₁` and `C₂` be finite realizations of sizes `r + 1` and `t + 1`, and let `φ` be a function on
`GL_(r+t+2)` of the adeles. `RepresentsSlice C₁ C₂ φ s g z` says that the tensor `z` represents
the height-twisted Levi slice of `φ` at `g`: for every adelic Levi element `M`,

`twisted φ s (M g) = levFactor s M · finiteSliceEvaluation C₁ C₂ z M`.

Since `levFactor` never vanishes and `finiteSliceEvaluation` is injective, the representing tensor
is unique (`RepresentsSlice.unique`). Right translation by an element that preserves
`twisted φ s` preserves the property (`RepresentsSlice.mul_right`), and
`exists_representsSlice_compact` gives a representing tensor at every element of the standard
compact subgroup when `HasFiniteSliceSpan C₁ C₂ φ` holds. For a cuspidal-pair section `φ`
(`IsSection T T' φ`) and a local parabolic element `p` at a finite place `v`,
`RepresentsSlice.blockAt_parabolic` shows that left translation by `blockAt F r t v p` turns a
representing tensor `z` into `levFactor s (q) • finiteSliceAction C₁ C₂ v l z`, where `l` is the
Levi projection of `p` and `q` its adelic insertion; this is the global unipotent invariance and
Levi covariance of `twisted φ s` (`twisted_levi_blockAt_parabolic`) read through the evaluation.

## The semilocal slice

Assume `IsSection T T' φ` and `HasFiniteSliceSpan C₁ C₂ φ`. For `k₀` in the standard compact
subgroup and a family `y`, `exists_semilocalSlice` gives a tensor representing the twisted Levi
slice of `φ` at `blockSemilocal r t S y * k₀`, and `semilocalSlice S hφ hspan s k₀ y` is that
tensor (`semilocalSlice_spec`). The proof writes each `y v` as `p v * k v` with `p v` in the local
parabolic subgroup and `k v` integral (`FiniteAdelicGL.exists_local_parabolic_mul_integral`). The
element `κ = blockSemilocal r t S k * k₀` is in the standard compact subgroup, so a representing
tensor exists at `κ`; inserting the parabolic factors one place at a time, by induction over the
subsets of `S`, `RepresentsSlice.blockAt_parabolic` keeps a representing tensor at each stage.

- `semilocalSlice_covariant`: changing `y` at one place `v ∈ S` by left multiplication with a
  local parabolic element `p` multiplies the slice by `levFactor s q` and applies
  `finiteSliceAction C₁ C₂ v l`, where `l` is the Levi projection of `p` and `q` its insertion.
- `semilocalSlice_right_invariant`: if `k₀` has identity components at all places of `S`, there
  are open subgroups `J v` of `GL_((r+1)+(t+1))(F_v)`, `v ∈ S`, contained in the integral
  subgroups, such that
  changing `y` at one place `v` by right multiplication with an element of `J v` does not change
  the slice. Here `J v` is the preimage, under the block insertion at `v`, of an open subgroup
  of the finite adelic group under which `φ` is right invariant, intersected with the integral
  subgroup; insertions at `v` commute with `k₀` and preserve the height twist.

Both follow from uniqueness of the representing tensor.

## Provenance

The module is derived and internal; it states no external theorem. It carries the construction
of the one-place module `CuspidalPairEisensteinPadicLocalSlice` over to finitely many finite
places at once, as a step toward the factorization of the block-swap (intertwining) integral of
a cuspidal-pair section over finitely many places into the local intertwining integrals of
F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for GL(n)*,
Amer. J. Math. 106 (1984), 67–111, (0.1), p. 72; compare C. Mœglin and J.-L. Waldspurger,
*Le spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup. (4) 22 (1989), 605–674, §II.1 and
the proof of Lemma III.1.
