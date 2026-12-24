# Root homomorphisms for pinned dual groups come from coroots

The module `Langlands.Endoscopy.Cover.PinnedDualGroupRootsForward` proves
`PinnedDualGroup.RootsStatement` (module `Langlands.Endoscopy.Cover.PinnedDualGroup`) as the
theorem `PinnedDualGroup.roots`. Take a pinned dual group `D : PinnedDualGroup P b L` and a
nonzero cocharacter `y` of `T_K`. The statement says that a homomorphism
`u : Multiplicative ℂ →* ComplexGL L.n` with `u ≠ 1` and
`TransferFactor.IsDualRootHom L.group D.torusEmbedding y u` exists exactly when `y` is a coroot
of `P`. Here `IsDualRootHom` asks that `u` takes values in `L.group` over `1`, and that
`j(t) u(c) j(t)⁻¹ = u(t(y) c)` for every `t` in the dual torus, where `j = D.torusEmbedding`.

The converse half, that every coroot has such a `u`, is
`PinnedDualGroup.exists_isDualRootHom_of_mem_range_coroot` in
`Langlands.Endoscopy.Cover.PinnedDualGroupRoots`. That module also has the reduction
`PinnedDualGroup.roots_of_forward`. This module proves the forward half,
`PinnedDualGroup.mem_range_coroot_of_isDualRootHom`, and combines the two.

`u` is only an abstract group homomorphism: no continuity or algebraicity is assumed. The
forward half is a form of the classical fact that the Lie algebra of a one-dimensional unipotent
subgroup normalized by a maximal torus, with a nontrivial character, is a root space, so the
character is a root. That `u` is algebraic is proved here from its additivity and the torus
equivariance. The rest of the proof is the matrix argument of `Langlands.Stabilization.Elliptic.DualModelConstruction.coroot_of_curve`
(module `Langlands.Stabilization.Elliptic.DualModel.Tangent`). That theorem works with a
torus that is diagonal in the standard basis; here the torus is diagonalized in a basis of weight
vectors.

## Proof

Write `v(r) = u(r)` for `r ∈ ℂ` and `Y` for the cocharacter lattice of `T_K`.

1. **`y` has infinite order** (`PinnedDualGroup.zsmul_eq_zero_of_ne_zero`). `D.datum` identifies
   `Y` with the character lattice of the split maximal torus of the pinning. That lattice is
   free (`TorusSurjectionIsogenySection.characterLattice_free_finite`).
2. **A weight basis.** The weight spaces of `D.rep` for the maximal torus of the pinning are
   independent (`SplitPinning.iSupIndep_representationWeightSpace`) and span `ℂⁿ`
   (`SplitPinning.iSup_representationWeightSpace_eq_top`). The collected basis `B` of the
   internal direct sum has each `B i` in the weight space of a weight `κ_i`. On that weight
   space `j(t)` acts by `t(D.datum.weightMap κ_i)`
   (`PinnedDualGroup.torusEmbedding_mulVec_of_mem`, from
   `SplitPinning.rationalMatrix_torusPoint_mulVec_of_mem` and the defining property
   `characterValues_torusPoint` of `D.torusPoint`).
3. **Laurent entries** (`RootsForward.laurent_entries_of_eigenbasis`). Let `f_{ik}(r)` be the
   `i`-th coordinate of `v(r) B_k`. Equivariance gives
   `f_{ik}(t(y) r) = t(w_i - w_k) f_{ik}(r)`. For `y` of infinite order, every `z ∈ ℂ^×` is
   `t(y)` for some character `t` (`RootsForward.exists_dualPoint_apply_eq`, extending a character
   from `ℤ y` by `Langlands.Topology.exists_complex_character_extension`). Moreover, if every
   character trivial on `y` is trivial on `w`, then `w ∈ ℤ y`
   (`RootsForward.mem_zmultiples_of_dualPoint`). Hence each nonzero `f_{ik}` is a Laurent
   monomial `r^m f_{ik}(1)` on `ℂ^×` (`RootsForward.mem_laurentFunctions_of_scaling`). The
   matrix entries of `v` are linear combinations of the `f_{ik}`.
4. **Polynomial entries** (`RootsForward.polyCurve_of_laurent`). Take a common exponent with
   `r^N v(r) = P(r)` on `ℂ^×` for a polynomial matrix `P`. Then
   `v(r + 1) = v(r) v(1)` gives the polynomial identity
   `X^N P(X + 1) = (X + 1)^N P(X) v(1)` (`RootsForward.laurent_shift_identity`). It holds off
   `{0, -1}`, hence everywhere. For `N > 0`, evaluating at `-1` gives `P(0) = 0`, so `X` divides
   `P` and `N` drops by one. For `N = 0`, evaluating at `0` gives `P(0) v(1) = v(1)`, so
   `P(0) = 1 = v(0)`. So `v` is a `PolyCurve`.
5. **Injectivity** (`RootsForward.injective_of_conj`). If `v(d) = 1` with `d ≠ 0`, conjugating by
   `j(t)` gives `v(t(y) d) = 1` for all `t`, hence `v = 1` on `ℂ^×` and so everywhere. This
   contradicts `u ≠ 1`. So `PolyCurve.velocity_ne_zero` gives a nonzero velocity `V` at `0`.
6. **The Lie vector** (`PinnedDualGroup.exists_kernelDifferential_eq_velocity`). The values of
   `v` lie in `L.dual`, which is the image of `D.matrix` (`D.dual_eq`). `D.rep` is a closed
   immersion. So the polynomial matrix of `v` is the matrix of a point of `D.group` with values
   in `ℂ[X]` (`polynomial_mem_affineRange`). Specializing `X ↦ ε` gives a dual-number point
   reducing to `1`, that is, a Lie algebra vector `ℓ`. By `affineMatrix_lieKernel`, the
   differential `D.rep.kernelDifferential ℂ ℓ` is the `ε`-coefficient of its matrix, which is
   `V` (`snd_aeval_eps`).
7. **The weight of `ℓ`.** The coefficient of `X` in `j(t) P(X) j(t)⁻¹ = P(t(y) X)` gives
   `j(t) V j(t)⁻¹ = t(y) V` (`RootsForward.velocity_conj`). So `V` maps a weight vector of
   weight `κ` to a common eigenvector of `j(T̂)` with eigenvalue `t(y + D.datum.weightMap κ)`.
   Its coordinates in `B` vanish off the weight `κ + χ`, where `D.datum.weightMap χ = y`
   (`RootsForward.wt_eq_of_repr_ne_zero`, separating characters by
   `eq_of_forall_dualPoint_eq`). Hence `V` lies in `SplitPinning.representationWeightShift D.rep χ`.
   Since `D.rep` is a monomorphism,
   `SplitPinning.mem_weightSpace_of_kernelDifferential_mem_representationWeightShift` puts `ℓ`
   in the adjoint weight space of `χ`.
8. **`y` is a coroot.** `ℓ ≠ 0` because `V ≠ 0`, and `χ ≠ 0` because `y ≠ 0`. So `χ` is in
   `roots D.pinning.inclusion`, which is the set of roots of the root datum of the pinning
   (`D.pinning.isRootDatum`). If `χ = α` for a root `α`, then
   `y = D.datum.weightMap α = P.coroot (D.datum.indexEquiv α)` (`D.datum.root_weightMap`).

## Contents

Generic statements, in the namespace `Langlands.Endoscopy.Cover.RootsForward`:

* `laurentFunctions`: the `ℂ`-submodule of functions `f : ℂ → ℂ` with `r^N f(r) = p(r)` for
  `r ≠ 0`, for some `N` and some polynomial `p`. Also `mem_laurentFunctions`,
  `mem_laurentFunctions_of_eq`, `zpow_mul_mem_laurentFunctions` (Laurent monomials),
  `exists_common_laurent` (a common exponent for finitely many functions) and
  `poly_eq_of_eval_eq_off` (a polynomial is determined off a finite set).
* `mem_zmultiples_of_dualPoint`, `exists_dualPoint_apply_eq`: the character facts above, for an
  abelian group `Y` and characters `Multiplicative Y →* ℂˣ`.
* `mem_laurentFunctions_of_scaling`: a function with `f(t(y) r) = t(w) f(r)` for all
  characters `t`, where `y` has infinite order, is in `laurentFunctions`.
* `repr_mulVec_of_eigen`: coordinates of `M v` in a basis of eigenvectors of `M`.
* `laurent_entries_of_eigenbasis`: step 3, for a homomorphism `j` from the characters of `Y` to
  `GL_m(ℂ)` that is diagonal in a basis `B` with eigenvalue `t(wt i)` on `B i`.
* `laurent_shift_identity`, `polyCurve_of_laurent`: step 4.
* `injective_of_conj`: step 5.
* `velocity_conj`: conjugation rescaling the parameter of a `PolyCurve` by `λ` multiplies its
  velocity by `λ`.
* `wt_eq_of_repr_ne_zero`: a common eigenvector of the `j(t)` with eigenvalues `t(z)` has
  nonzero coordinates only at basis vectors of weight `z`.

For pinned dual groups, in the namespace `Langlands.Endoscopy.Cover.PinnedDualGroup`:

* `zsmul_eq_zero_of_ne_zero D hy`: step 1.
* `torusEmbedding_mulVec_of_mem D hw t`: `j(t)` acts on the weight space of `κ` by
  `t(D.datum.weightMap κ)`.
* `exists_kernelDifferential_eq_velocity D hv hmem`: step 6, for a `PolyCurve` with values in
  the range of `D.matrix`.
* `mem_range_coroot_of_isDualRootHom D hy hu1 hu`: the forward half.
* `PinnedDualGroup.roots : PinnedDualGroup.RootsStatement`: the statement, from
  `roots_of_forward` and the forward half.
