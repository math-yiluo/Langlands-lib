# Exactness of archimedean `K`-finite block induction in one coordinate

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.BlockInductionSubquotient`,
namespace `Langlands.NormalizedIntertwining.Archimedean`, with auxiliary definitions in the
sub-namespace `BlockInductionSubquotient`. The module defines the subspaces `I_j(W)` of a block
induction and restricted actions on subquotients. It states
`BlockInductionSubquotientStatement` and does not prove it. The only proofs in the file are the
defining identities of the auxiliary objects and the axioms of a Lie algebra map for
`subquotientLie`.

## Setting

`F` is `ℝ` or `ℂ`, `B : BlockShape N` is a block shape of `N`, `A : Blocks F B` is a family of
blocks `A_i` of `GL_{N_i}(F)` (`N_i = B.size i`), `s : Fin B.length → ℂ` are exponents, and
`j : Fin B.length` is the selected coordinate. The block induction `I(A, s)` is the space
`inducedKFinite A s` of `K`-finite functions on `GL_N(F)`, `K = unitaryCompact F N`, with the
compact action `inducedRep A s` and the Lie action `inducedLie A s` of the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`. The `(𝔤, K_j)`-module of
the block `A_j` is `(A j).KFinite` with the actions `(A j).gkRep` and `(A j).gkLie`. For a
function `f` on `GL_N(F)` and `k ∈ K`, `slice B s f k` is the function
`m ↦ (∏_i |det m_i|^{s_i} δ_P(m)^{1/2})⁻¹ f(m k)` on the block Levi; for `f ∈ I(A, s)` it is
the value `f(k) ∈ A_1 ⊗ ⋯ ⊗ A_r`, realized as a function on the Levi. Since
`GL_N(F) = P K`, an element of `I(A, s)` is determined by its slices at the points of `K`
(this is the compact picture `compactRestriction` of `Basic`).

`(𝔤, K)`-submodules are expressed by the Library's `Langlands.Archimedean.IsGKSubmodule ρ π W`
(stable under `ρ k` for all `k` and under `π X` for all `X`), and `(𝔤, K)`-maps by
`HarishChandraPair.coefficientIntertwiners`; `InducedMap A s A' s'` is the space of
`(𝔤, K)`-maps `I(A, s) → I(A', s')`. `Function.update A j b` is the family `A` with the block
`b` in place of `A_j`. From the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTensor`, `LeviTensor.leviSpan U`
is the span of the product functions `m ↦ ∏_i w_i(m_i)` with `w_i ∈ U i`, and
`LeviTensor.tensorOp L` (`⊗_i L_i`) applies the linear map `L i` in the `i`-th variable of a
function on the block Levi.

## Definitions

- `Subquotient W U`, for subspaces `W`, `U` of a complex vector space `V`: the quotient
  `W ⧸ U.comap W.subtype` of `W` by `W ∩ U`. When `U ≤ W` this is `W ⧸ U`.
- `subquotientRep ρ hW hU` and `subquotientLie π hW hU`: for a representation `ρ` of a group
  `K` on `V` and a Lie algebra map `π : L → End(V)`, with `W` and `U` stable, the restricted
  quotient actions on `Subquotient W U`: restriction to `W`, then the quotient by `W ∩ U`. The
  first is Mathlib's `Representation.subrepresentation` followed by
  `Representation.quotient`; the second is built from `Submodule.mapQ` of the restrictions
  `LinearMap.restrict (π X)`. The identities `subquotientRep_mk` and `subquotientLie_mk` give
  their values on classes `[w]`: `[ρ k w]` and `[π X w]`.
- `coordinateSpaces A j W`, for a subspace `W` of `(A j).KFinite`: the family of subspaces of
  functions on `GL_{N_i}(F)` equal to `(A i).KFinite` for `i ≠ j` and to the image of `W` under
  the inclusion `(A j).KFinite → (GL_{N_j}(F) → ℂ)` for `i = j`.
- `inducedCoordinate A s j W`, written `I_j(W)` below: the subspace of `inducedKFinite A s` of
  the functions `f` such that `slice B s f k ∈ LeviTensor.leviSpan (coordinateSpaces A j W)`
  for every `k ∈ K`. It is defined as the preimage under `compactRestriction` of the functions
  on `K` with values in that span; `mem_inducedCoordinate` is the slice description.
- `coordinateOperator j L`, for a linear map `L` on functions on `GL_{N_j}(F)`: the family of
  operators equal to `L` at `j` and to the identity elsewhere, so that
  `LeviTensor.tensorOp (coordinateOperator j L)` applies `L` in the `j`-th variable.

## Statements

`BlockInductionKernelFor F` (clause 1). For all `N`, `B`, `A`, `s` and `j`:

- for every `W ≤ (A j).KFinite` that is a `(𝔤, K_j)`-submodule, `I_j(W)` is a
  `(𝔤, K)`-submodule of `I(A, s)`;
- for every block `b` of `GL_{N_j}(F)` and every surjective `(𝔤, K_j)`-map
  `a : (A j).KFinite → b.KFinite`, there is a `(𝔤, K)`-map
  `Φ : I(A, s) → I(Function.update A j b, s)` (an `InducedMap`) such that `Φ` is surjective,
  `ker Φ = I_j(ker a)`, and for every linear map `L` on functions on `GL_{N_j}(F)` that agrees
  with `a` on `(A j).KFinite` (`L v = a v` as functions), every `f ∈ I(A, s)` and every
  `k ∈ K`,

  `slice B s (Φ f) k = tensorOp (coordinateOperator j L) (slice B s f k)`.

`BlockInductionQuotientFor F` (clause 2). For all `N`, `B`, `A`, `s`, `j`, and all
`(𝔤, K_j)`-submodules `U ≤ W` of `(A j).KFinite` (with stability proofs `hW`, `hU`), every
block `b` of `GL_{N_j}(F)`, and every surjective `(𝔤, K_j)`-map
`a : b.KFinite → Subquotient W U` into the restricted quotient actions
`subquotientRep (A j).gkRep hW.1 hU.1` and `subquotientLie (A j).gkLie hW.2 hU.2`: given proofs
`hIW`, `hIU` that `I_j(W)` and `I_j(U)` are `(𝔤, K)`-submodules of `I(A, s)`, there is a
`(𝔤, K)`-map `Ψ : I(Function.update A j b, s) → Subquotient (I_j(W)) (I_j(U))`, into the
restricted quotient actions of `inducedRep A s` and `inducedLie A s`, such that

- `Ψ` is surjective;
- `Ψ` is bijective if `a` is bijective;
- for every linear map `L` on functions on `GL_{N_j}(F)` that lifts `a` (for each
  `v ∈ b.KFinite` there is `w ∈ W` with `w = L v` as functions and `[w] = a v`), every
  `h ∈ I(Function.update A j b, s)`, every `f ∈ I_j(W)` with `Ψ h = [f]`, and every `k ∈ K`,

  `slice B s f k - tensorOp (coordinateOperator j L) (slice B s h k)`
  `∈ LeviTensor.leviSpan (coordinateSpaces A j U)`.

`BlockInductionSubquotientStatement` is `(BlockInductionKernelFor ℝ ∧ BlockInductionQuotientFor ℝ)
∧ (BlockInductionKernelFor ℂ ∧ BlockInductionQuotientFor ℂ)`.

## Remarks on the formulation

- **Stability proofs as arguments in clause 2.** The restricted quotient actions on
  `I_j(W) ⧸ I_j(U)` are defined only from proofs that `I_j(W)` and `I_j(U)` are stable, so
  clause 2 takes such proofs `hIW`, `hIU` as arguments. The first part of clause 1 supplies
  them, and since they are proofs of propositions the conclusion does not depend on which
  ones are given.
- **The slice formulas do not depend on the choice of `L`.** The slices of a `K`-finite vector
  of a block induction lie in the span of products of `K_i`-finite vectors of the blocks
  (`slice_mem_kFiniteLeviProduct`, module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.SliceKFinite`), and
  `LeviTensor.tensorOp_eq_of_eqOn` shows that `⊗_i L_i` on `leviSpan U` depends only on the
  restrictions of the `L i` to the `U i`. In clause 1 an extension `L` of `a` exists because
  `(A j).KFinite` has a linear complement; the formula says that `Φ` applies `a` in the `j`-th
  variable of each compact slice. In clause 2 two lifts of `a` differ by maps into `U`, which
  change `⊗_i L_i` of a slice of `h` only by an element of
  `leviSpan (coordinateSpaces A j U)`; lifts exist because `W → W ⧸ U` is surjective. The
  formula says that `Ψ` applies `a` in the `j`-th variable of each compact slice, modulo the
  slices of `I_j(U)`.
- **The slice formula determines `Ψ`.** If `f, f' ∈ I_j(W)` both satisfy the slice condition
  for `h`, then every slice of `f - f'` lies in `leviSpan (coordinateSpaces A j U)`, so
  `f - f' ∈ I_j(U)` and `[f] = [f']`. Likewise, in clause 1 the slice formula determines `Φ`,
  since a vector of a block induction is determined by its slices on `K`.
- **No realization of the abstract quotient.** In clause 2 the quotient `W ⧸ U` is not assumed
  to be the `(𝔤, K_j)`-module of a block; it enters only through the surjection `a` from a
  block `b` (for instance a standard module mapping onto it). No irreducibility or
  admissibility hypothesis is placed on `A` or `b`.
- **Extreme cases.** For `W = ⊤`, `I_j(⊤)` is the whole of `I(A, s)`, by
  `slice_mem_kFiniteLeviProduct`; for `W = ⊥`, `I_j(⊥)` is zero, because then the `j`-th factor
  of every product is zero, all slices vanish and `GL_N(F) = P K`. This file does not prove
  these two facts.

## Provenance

The statement is derived: it is the one-coordinate form, in the compact picture, of the
exactness of normalized parabolic induction on Harish-Chandra modules.

- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, §5.2.1 and Lemma 5.2.2,
  printed pp. 140–141: the induced representations of a parabolic subgroup in the compact
  picture, and the description of their `K`-finite vectors as the right `K`-finite smooth
  functions whose values on `K` lie in a finite-dimensional space of `K ∩ P`-finite vectors of
  the inducing representation (stated there for an admissible, finitely generated inducing
  representation). The block inductions of the module `Basic` and the compact
  picture `compactRestriction` realize this for the standard block parabolics of `GL_N(ℝ)` and
  `GL_N(ℂ)`, with the values on `K` read through `slice`.
- A. I. Badulescu and D. Renard, *Unitary dual of GL(n) at archimedean places and global
  Jacquet–Langlands correspondence*, Compositio Math. 146 (2010), 1115–1164, §2.4, printed
  pp. 1123–1124: the product `π_1 × π_2 = i_{(n_1, n_2)}(π_1 ⊗ π_2)` by normalized parabolic
  induction and its linear extension to the Grothendieck groups `R(G_n)`, which uses that
  normalized induction respects exact sequences in each factor.

**Why the statement holds.** Clause 1: applying a `K_j`-equivariant linear map in the `j`-th
variable of the compact slices commutes with the compact actions and, by the slice formulas
for right derivatives, with the Lie actions, so it gives a `(𝔤, K)`-map `Φ`. Its kernel is
`I_j(ker a)` by the exactness of tensor products of vector spaces, applied to each slice. It is
surjective because a `K_j`-equivariant linear section of `a` (which exists since
`b.KFinite` is a sum of finite-dimensional representations of the compact group `K_j`) lifts
each compact slice compatibly with `K ∩ P`, and the lifted slices define a function on
`GL_N(F) = P K`. Clause 2: a `K_j`-equivariant linear section of `W → W ⧸ U`, composed with
`a`, lifts `a` to a `K_j`-equivariant map `b.KFinite → W`; it is compatible with the Lie
actions modulo `U`, so applying it to the slices gives a `(𝔤, K)`-map into
`I_j(W) ⧸ I_j(U)`. Surjectivity follows from a `K_j`-equivariant section of `a`, and
injectivity when `a` is injective follows from the exactness of tensor products of vector
spaces again. In the same directory, the module `LeviTransfer` treats the transfer of induced
functions along blockwise maps, and `CompactLeviSlice` the evaluation of compact Levi slices in
all but one block coordinate.
