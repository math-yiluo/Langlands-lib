# Supercuspidal representations of `GL_n`, `n ≥ 2`, are infinite dimensional

Module: `Langlands.Representation.Classification.SupercuspidalInfiniteDimensional`.

## Statements

* `Langlands.exists_openSubgroup_trivial_of_finiteDimensional ρ hρ`: a smooth representation
  `ρ` of a topological group `G` on a finite-dimensional complex vector space is trivial on an
  open subgroup `K` of `G`, that is, `ρ k = 1` for all `k ∈ K`.
* `Langlands.GeneralLinear.not_finiteDimensional_of_isSupercuspidal hn π hπ`: let `F` be a
  nonarchimedean local field, `n ≥ 2`, and `π` a representation of `GL_n(F)` on a nonzero complex
  vector space `V` which is supercuspidal in the sense of `GeneralLinear.IsSupercuspidal`
  (admissible, with vanishing Jacquet modules along the unipotent radicals of all proper block
  parabolics and their conjugates). Then `V` is not finite dimensional.

This is a standard fact (for instance Bernstein–Zelevinsky 1976, §3, or Bushnell–Henniart, *The
local Langlands conjecture for GL(2)*, §9): a finite-dimensional smooth irreducible
representation of `GL_n(F)` is trivial on `SL_n(F)`, hence a character of the determinant, and
such a character has a nonzero Jacquet module.

## Proof

*Open kernel.* Choose a basis `b` of `V`. Each `b i` is fixed by an open subgroup `K i`; the
finite infimum `K = ⨅ i, K i` is an open subgroup fixing every basis vector, so `ρ k = 1` for
`k ∈ K`.

*Unipotent radical.* Let `B` be the two-block shape of sizes `(1, n - 1)`
(`CuspidalSupport.LeviAdmissibility.twoBlock n 0`), and `N` the unipotent radical of its upper
block parabolic. For `g ∈ N`, both `g` and `g⁻¹` agree with the identity matrix outside the upper
right block (`splitUnipotent_of_mem_twoBlock`). Choose a uniformizing element `ϖ` of `F`
(`Iwasawa.exists_isUniformizingElement`). By `torus_conj_eventually_mem`, there is `N₀ ∈ ℤ` such
that `t g t⁻¹ ∈ K` for the diagonal element `t = diag(ϖ ^ λ)` whenever `λ` is antitone with
`λ 0 - λ 1 ≥ N₀`; the vector `λ = (max N₀ 0, 0, …, 0)` qualifies. Then
`π g = π t⁻¹ π (t g t⁻¹) π t = π t⁻¹ π t = 1`.

*Jacquet module.* The parabolic of `B` is proper, since a full upper block parabolic has at most
one block (`CuspidalSupport.block_indices_subsingleton_of_parabolic_eq_top`). The conjugate
`B.conjugateUnipotent 1` of `N` by the identity is `N`, so it acts trivially. Hence the span of
the vectors `π x w - w` defining the coinvariants is `0`, and a nonzero `v ∈ V` has nonzero image
in the Jacquet module `Jacquet.Coinvariants π (B.conjugateUnipotent 1)`, contradicting the
vanishing of this module required by supercuspidality.
