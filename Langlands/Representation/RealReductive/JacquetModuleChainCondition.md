# A chain condition criterion for the Jacquet module

The module `Langlands.Representation.RealReductive.JacquetModuleChainCondition` proves
`GKModule.wellFounded_jacquetSubmodules_of_eigenvalues`. Let `X` be a `(𝔤_ℂ, K)`-module and
`P` a parabolic pair with `X / 𝔫 X` finite dimensional (instance argument
`[FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P 1)]`), and let `S` be a finite set of
complex numbers (`S : Finset ℂ`). Suppose that for all `𝔤_ℂ`-stable subspaces `V' < V''` of
the Jacquet module `X^*[𝔫] = X.jacquetModule P` (elements of `X.JacquetSubmodules P`) there are
`q ∈ V''`, `q ∉ V'` and `c ∈ S` with `q ∘ π(H₀) - c q ∈ V'`, where `H₀` is the regular element
`P.regularComplex`. Then `X.JacquetSubmodules P` satisfies `WellFoundedLT` and
`WellFoundedGT`: the `𝔤_ℂ`-stable subspaces of the Jacquet module satisfy the descending and the
ascending chain conditions.

This is the chain argument in the proof of Wallach, *Real Reductive Groups I* (1988),
Lemma 4.1.3 (printed pp. 109–110). Wallach shows that every nonzero subquotient has a nonzero
weight vector for a Cartan subalgebra `𝔥` with weight in a finite set, notes that the sum `W`
of the corresponding generalized weight spaces is finite dimensional, and compares chains of
submodules through their intersections with `W`. Here the single operator `π(H₀)` takes the
place of `𝔥`; the hypothesis on `S` is what the highest weight argument provides.

## Linear algebra

- `aeval_sub_eval_smul_mem`: if `B` is `T`-stable and `T q - c q ∈ B`, then
  `p(T) q - p(c) q ∈ B` for every polynomial `p` (induction on `p`).
- `exists_maxGenEigenspace_lift`: let `A` be a finite-dimensional and `B` an arbitrary
  `T`-stable subspace, `q ∈ A`, `q ∉ B` and `T q - c q ∈ B`. Write the characteristic
  polynomial of `T` on `A` as `(t - c)^a r(t)` with `r(c) ≠ 0`
  (`Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd`). Then `ξ = r(T) q` lies in
  `A`, is killed by `(T - c)^a` (Cayley–Hamilton, `LinearMap.aeval_self_charpoly`), and
  `ξ - r(c) q ∈ B`, so `ξ ∉ B`. Thus `ξ` is a generalized eigenvector of `T` for `c` in `A`
  and not in `B`.
- `aeval_dualMap_apply`: for the transpose `h.dualMap : λ ↦ λ ∘ h`,
  `p(h.dualMap) λ = λ ∘ p(h)`.

## The chain argument

Let `T` be the transpose of `π(H₀)`, `G_c` the intersection of the Jacquet module with the
generalized eigenspace of `T` for `c`, and `W = Σ_{c ∈ S} G_c`. Each `G_c` is finite
dimensional by `finiteDimensional_of_genEigen` (module `JacquetModuleWeights`), hence so is
`W`. The map `V ↦ V ∩ W` (as a subspace of `W`) from `X.JacquetSubmodules P` to the
subspaces of `W` is strictly monotone: for `V' < V''` take `q`, `c` as in the hypothesis,
`k` with `q` vanishing on `𝔫^k X` (`mem_jacquetModule_iff`), and apply
`exists_maxGenEigenspace_lift` to `A = V'' ∩ (𝔫^k X)^⊥`, which is finite dimensional
(`finiteDimensional_dualAnnihilator_nilradicalPower`) and `T`-stable (`π(H₀)` preserves
`𝔫^k X`), and to `B = V'`, which is `T`-stable because it is `𝔤_ℂ`-stable. The resulting
`ξ` lies in `V'' ∩ W` and not in `V'`. The subspaces of the finite-dimensional `W` satisfy
both chain conditions, and these pull back along a strictly monotone map
(`StrictMono.wellFoundedLT`, `StrictMono.wellFoundedGT`).
