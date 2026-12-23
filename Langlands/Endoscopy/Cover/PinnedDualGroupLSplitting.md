# Pinned dual groups of quasi-split groups as L-group splittings

This module connects the pinned realizations of `Langlands.Endoscopy.Cover.PinnedDualGroup`
with the matrix model of L-group data used by the transfer factors,
`TransferFactor.IsLGroupSplitting` (module `Langlands.Endoscopy.TransferFactor.EndoscopicGroup`).

Let `d : GaloisPinningData F K G` be pinning data of a group `G` over `F`, split over `K`, with
root pairing `P = d.toSplitPinning.rootDatum` and base `b = d.toSplitPinning.base`. Suppose
`IsRationalSplitting d`, so that `d` is an `F`-splitting: the Galois action on the based root
datum preserves the base. The main result is the following. A pinned realization
`Cover.IsPinnedRealization P b q L j x s` of this root datum is then an L-group splitting
`TransferFactor.IsLGroupSplitting L.group d q.toMonoidHom j x s`.

The two predicates differ in one clause. In `IsPinnedRealization`, the field `stable` lets the
action of `s w` on the torus `j(T̂)` be the Galois action of `q w` followed by the inverse of
some Weyl element `ω`. `IsLGroupSplitting` asks for the Galois action itself. The module shows
that `ω = 1` when the Galois action permutes the simple coroots, which holds for an `F`-splitting.

## Source

Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), §1.2,
p. 5 of the retained PDF (`langlands-shelstad-1987-definition-transfer-factors`). There a
splitting `spl = (B, T, {X_α})` of `Ĝ` is required to be preserved by the L-action `ϱ`, that is,
to be a Γ-splitting. The action of `W_F` on `Ĝ` through the semidirect product `Ĝ ⋊ W_F`
therefore preserves `spl`, and on `T` it is the Galois action transported from the based root
datum of `G`. The derived result here says the following. If a matrix section preserves the
splitting and acts on the torus as the Galois action up to the Weyl group, then the Weyl
correction is trivial. This uses the standard fact that only the identity of the Weyl group
preserves a base.

## Characters with values in `ℂ^×`

* `exists_dualPoint_ne_one`: for a nonzero element `c` of an abelian group `C` there is a
  homomorphism `χ : Multiplicative C →* ℂˣ` with `χ c ≠ 1`. The proof takes a prime `p`
  dividing the order of `c` in the cyclic subgroup `⟨c⟩`. Every prime divides the order `0`
  of an element of infinite order. On `⟨c⟩` it defines the character sending `c` to a primitive
  `p`-th root of unity. It then extends this character to `C` by the extension criterion
  `Langlands.Ngo.Local.imageDual` for characters with values in `ℂ^×`.
* `eq_of_forall_dualPoint_eq`: such characters separate the points of `C`. Apply the previous
  result to `c - c'`.

## The Weyl correction is trivial

The setting is `IsDualSplitting grp P b j x s` (module `Langlands.Endoscopy.TransferFactor.ChiEmbedding`)
for a split pairing `P` with base `b`.

* `IsDualSplitting.dualPoint_coroot_eq`: suppose `s w` conjugates the simple root
  homomorphism `x i` to `x i'` and acts on the torus by a map `A`, that is,
  `s w * j t * (s w)⁻¹ = j (A t)`. Then `A t` takes at `α_{i'}^∨` the value of `t` at
  `α_i^∨`. To see this, conjugate the relation `j t * x i 1 * (j t)⁻¹ = x i (t α_i^∨)` by
  `s w`. Then compare with the same relation for `i'` and `A t`, and use injectivity of `x i'`.
* `IsDualSplitting.weyl_eq_one`: assume the index type is finite, `P` is reduced, and `s w`
  acts on the torus by `weylOnDual P ω⁻¹ ∘ dualAct (q w)`. If `σ = q w` is such that `σ⁻¹`
  carries each simple coroot to a simple coroot, then `ω = 1`. Proof: for a simple index `k`,
  let `σ⁻¹ α_k^∨ = α_i^∨` and let `s w` carry `x i` to `x i'` (field `section_root`).
  Separation of points by characters and the previous result give
  `σ⁻¹ (ω⁻¹ α_{i'}^∨) = α_i^∨ = σ⁻¹ α_k^∨`, so `ω⁻¹ α_{i'}^∨ = α_k^∨`. Hence the
  permutation of root indices induced by `ω⁻¹` maps the simple indices into themselves. Since
  there are finitely many indices it permutes them, so `ω⁻¹` is a based automorphism.
  `Langlands.LinearAlgebra.RootDatumEllipticDescent.weyl_eq_one_of_mem_based` then gives
  `ω⁻¹ = 1`.

## L-group splittings

Here `L : MatrixLGroup W` and `q : W →ₜ* (K ≃ₐ[F] K)`.

* `IsRationalSplitting.coroot_mem`: for an `F`-splitting `d` and `σ ∈ Gal(K/F)`, `σ⁻¹` carries
  the simple coroot `α_k^∨` to the simple coroot `α_i^∨` with
  `i = (d.galoisAction σ).indexEquiv.symm k`.
* `PinnedDualGroup.isLGroupSplitting_of_isPinnedRealization`: for an `F`-splitting `d`, the
  following holds for any matrix data `j`, `x`, `s` with
  `IsPinnedRealization P b q L j x s`. These data satisfy
  `IsLGroupSplitting L.group d q.toMonoidHom j x s`: the clauses of `IsDualGroupData` and
  `IsDualSplitting` are those of the field `splitting`. The Galois action on the torus comes
  from `stable` and `IsDualSplitting.weyl_eq_one`, with `d.finiteRootIndex` and
  `d.isReduced`.
* `PinnedDualGroup.isLGroupSplitting`: take the seven separately stated inputs of
  `PinnedDualGroup.isPinnedRealization` (`CentralizerStatement`, `RootsStatement`,
  `SimpleTitsExistsStatement`, `SimpleTitsUniqueStatement`, `BraidStatement`,
  `ContinuityStatement` and `WeilSectionStatement`), an `F`-splitting `d`, a pinned dual group
  `D : PinnedDualGroup P b L` and a pinned Weil section `s` of `D`. Then
  `(D.torusEmbedding, D.rootEmbedding, s)` is an L-group splitting of `L.group` for `d`.
* `IsPinnedSplitting.isLGroupSplitting`: the same conclusion for matrix data `(j, x, s)` with
  `IsPinnedSplitting P b q L j x s` (defined below), by unpacking the pinned dual group.

## Definitions

* `Cover.IsPinnedSplitting P b q L j x s`, for a split pairing `P` with base `b`,
  `q : W →ₜ* (K ≃ₐ[F] K)`, a matrix L-group `L` and matrix data
  `j : SplitDual F K T →* GL_n(ℂ)`, `x : I → (ℂ →* GL_n(ℂ))`, `s : W → GL_n(ℂ)`: there is a
  pinned dual group `D : PinnedDualGroup P b L` such that `s` is a pinned Weil section of `D`
  (`IsPinnedWeilSection P b L q D s`), `D.torusEmbedding = j` and `D.rootEmbedding = x`. It says
  that the matrix splitting `(j, x, s)` is the splitting `(T̂, B̂, {x_α})` of an actual complex
  reductive group `Ĝ` whose `ℂ`-points form `L.dual`, preserved by the Weil action as in
  Langlands–Shelstad §1.2. This is the content of a splitting of `Ĝ` that the abstract matrix
  predicate `IsLGroupSplitting` does not retain: an abstract matrix group with the same torus,
  root homomorphisms and section need not be the group of points of a reductive group, and its
  torus normalizer need not realize the Weyl group.
* `Data.EndoscopicDatum.matrixLGroup D`, for an endoscopic datum `D` of a twisted matrix
  L-group `L` (module `Langlands.Endoscopy.Data.Basic`): the subgroup `𝓗 = D.group` of
  `GL_n(ℂ) × W` as a matrix L-group with the same `n`. The connectedness required by
  `MatrixLGroup` is that of `𝓗 ∩ Ĝ`, which the field `dual_eq` identifies with the connected
  component of `1` in the centralizer of `s̃` in `Ĝ`; a connected component of a point is
  connected (`isConnected_connectedComponentIn_iff`). With `matrixLGroup_n` and
  `matrixLGroup_group` (both by definition), the results above apply on the endoscopic side to
  `D.matrixLGroup`, whose group is `D.group`. For the ambient group, a twisted matrix L-group
  `L` gives the matrix L-group `L.toMatrixLGroup`.

The module states no new propositions and proves the results above from the cited
Library results. The seven inputs of `PinnedDualGroup.isLGroupSplitting` and
`IsPinnedSplitting.isLGroupSplitting` enter as hypotheses.
