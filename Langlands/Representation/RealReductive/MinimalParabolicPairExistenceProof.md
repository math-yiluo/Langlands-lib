# Proof of the existence of a minimal parabolic pair

`minimalParabolicPairExistence` proves `MinimalParabolicPairExistenceStatement`:
every linear real reductive group `R : RealReductiveGroup 𝔸 G` has a parabolic pair
`P : ParabolicPair R` with `P.IsMinimal`.

## Source

Wallach, *Real Reductive Groups I* (1988), §2.1.6, printed pp. 44–45: `𝔞` is a
subspace of `𝔭` that is maximal among the abelian subalgebras of `𝔤` contained in
`𝔭`. Every `ad H`, `H ∈ 𝔞`, is self-adjoint, so `𝔤` is the sum of the restricted
root spaces `𝔤^μ`, and `H₀` is taken in the complement
`𝔞' = {H ∈ 𝔞 | μ(H) ≠ 0 for all μ ∈ Φ(𝔤, 𝔞)}` of finitely many hyperplanes. The
Lean proof follows this route, with one change: it diagonalizes `ad H` on the whole
algebra `𝔸` rather than on `𝔤`. The resulting `H₀` therefore has the same commutant
as `𝔞` in all of `𝔸`, which is more than the field `regular_spec` of
`ParabolicPair` needs.

## The maximal subspace

Let `C` be the set of submodules `a` of `𝔸` with `a ≤ 𝔤` (`R.lieAlgebra`), whose
elements are `†`-fixed and pairwise commute. `C` contains `⊥`, and `Submodule ℝ 𝔸`
satisfies the ascending chain condition because `𝔸` is finite-dimensional, so
`wellFounded_gt.has_min` gives `a ∈ C` such that no member of `C` strictly
contains `a`.

The key step (`key` in the proof) is that every `†`-fixed `X ∈ 𝔤` that commutes
with all of `a` lies in `a`. Otherwise `b = a ⊔ ℝ X` lies in `C` and strictly
contains `a`. It lies in `C` because `†` is linear and fixes `X` and `a`, and the
product `(y + cX)(y' + c'X)` of two elements of `b` is symmetric in its two
factors, since `y`, `y'` and `X` commute pairwise.

`key` is exactly `ParabolicPair.IsMinimal` for the split part `a`. It also gives
the field `mem_splitPart`: if a `†`-fixed `X ∈ 𝔤` commutes with every `Y ∈ 𝔤` that
centralizes `a`, it commutes in particular with each `H ∈ a`, because `a` is
commutative and contained in `𝔤`, so `X ∈ a` by `key`.

## The regular element

`exists_ker_le_of_isSymm_of_commute` is the linear-algebra core. Let `E` be a
finite-dimensional real vector space with a symmetric positive definite bilinear
form `B`, and let `T : A →ₗ[ℝ] Module.End ℝ E` be a linear family of pairwise
commuting operators that are symmetric for `B`. Then there is `H₀ ∈ A` with
`ker T H₀ ⊆ ker T H` for all `H`. The proof makes `B` an inner product, as
`iSup_eigenspace_ad_eq_top` in `Langlands.Representation.RealReductive.IwasawaLieAlgebra`
does, and uses Mathlib's simultaneous diagonalization of commuting symmetric
operators:

1. The joint eigenspaces `V χ = ⨅ H, eigenspace (T H) (χ H)`, `χ : A → ℝ`, span `E`
   (`LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute`) and are independent
   (`LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces`), so only finitely
   many of them are nonzero (`WellFoundedGT.finite_ne_bot_of_iSupIndep`).
2. For each of the finitely many `χ ≠ 0` with `V χ ≠ ⊥`, pick `w χ ≠ 0` in `V χ`.
   The subspace `p χ = {H | T H (w χ) = 0}` of `A` is proper, because
   `T H (w χ) = χ H • w χ`. A real vector space is not a finite union of proper
   subspaces (`Submodule.exists_forall_notMem_of_forall_ne_top`), so some `H₀` lies
   in no `p χ`. Then `χ H₀ ≠ 0` for every such `χ`.
3. Let `K` be the kernel of `T H₀` and `W = ⨆_{χ ≠ 0} V χ`. Then `V 0 ≤ K`,
   `V 0 ⊔ W = ⊤`, and `W` lies in the sum of the eigenspaces of `T H₀` for nonzero
   eigenvalues, so `K ⊓ W = ⊥` (`Module.End.eigenspaces_iSupIndep`). By the modular
   law, `K = (V 0 ⊔ W) ⊓ K = V 0 ⊔ (W ⊓ K) = V 0`, and `T H v = 0` for every
   `v ∈ V 0`.

`RealReductiveGroup.exists_regular_of_commute` applies this with `E = 𝔸`,
`B = involutionTraceForm R.dagger` (positive definite by
`involutionTraceForm_self_pos` and `R.dagger_isPositive`), `A = a` and
`T H x = H x - x H`. Each `T H` is symmetric because `H` is `†`-fixed
(`involutionTraceForm_mul_left`, `involutionTraceForm_mul_right`), and the `T H`
commute because `a` is commutative. The result is `H₀ ∈ a` such that every
`Y ∈ 𝔸` commuting with `H₀` commutes with all of `a`, which is `regular_spec`.

## Assembly

The parabolic pair has split part `a`, regular element `H₀`, the fields
`splitPart_le`, `dagger_eq` and `commute` from `a ∈ C`, `mem_splitPart` from `key`,
and `regular_spec` from the regular element. `key` is then its minimality.
