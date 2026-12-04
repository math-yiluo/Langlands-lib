# Trace duality for the standard lattices and the intertwining criterion

Let `K` be a nonarchimedean local field with ring of integers `O = 𝒪[K]` and
uniformizer `ϖ`. This module proves the duality statement that converts an
intertwining identity for the character `1 + Y ↦ ψ(tr(β Y))` of
`1 + ϖ^a M_n(O)` into a conjugacy of cosets, and combines it with
`rigid_supportSet` of `Langlands.BaseChange.AuxiliaryLocalRigidity`. The
resulting intertwining criterion holds for positive rank (`n` nonempty),
level `a ≥ 1`, a matrix `ζ ∈ M_n(O)` whose reduction satisfies
`IsRigidResidue`, and an additive character `ψ` of `K` nontrivial on `O`.
It is the intertwining input of the irreducibility proof in
`Langlands.BaseChange.AuxiliaryBetaCharacter` and
`Langlands.BaseChange.AuxiliarySupercuspidalCoefficient`. The residue
hypothesis cannot be dropped. For `ζ = 0` the character is trivial and every
`x ∈ GL_n(K)` intertwines it. For `n` of size at least two,
`diag(ϖ, 1, …, 1)` does not lie in `Kˣ · inducingCore`.

Henniart–Herb, *Automorphic induction for GL(n)*, Appendix A.1 (printed
p. 185), cite Gérardin [Ge] (see the Source section) for the irreducible
admissible supercuspidal representation `π(θ)` attached to a character `θ`
of `E'^×` extending their character `η` of `1 + p_{E'}^a`. They recall that
`π(θ)` is compactly induced from a character of
`E'^× (1 + ϖ^a End_{O_F}(O_{E'}))`, and they prove no intertwining
criterion. The proofs in this module are
internal; the double-duality step uses the Library lemma
`BushnellKutzko.separates_fg_submodule`.

## Statements

* `powerLattice ϖ k` is the `O`-submodule `ϖ^k M_n(O)` of `M_n(K)` for
  `k ∈ ℤ` (`mem_powerLattice`). It is spanned by the matrices with one entry
  `ϖ^k` (`powerLattice_eq_span`), hence finitely generated
  (`powerLattice_fg`).
* `traceDual M` is the set of `D ∈ M_n(K)` with `tr(D Y) ∈ ϖ O` for all
  `Y ∈ M`, where `ϖ O ⊆ K` is `maximalIdealInField 𝒪[K] K`
  (`mem_traceDual`).
* `traceDual_powerLattice_le`: the dual of `ϖ^k M_n(O)` is contained in
  `ϖ^{1-k} M_n(O)`, by pairing with the matrices with a single nonzero entry.
* `conjEquiv x` is the `O`-linear map `Y ↦ x⁻¹ Y x`, and
  `traceDual_map_conjEquiv_le` shows that the dual of a conjugated module is
  contained in the conjugate of the dual, by cyclicity of the trace.
* `exists_trace_mul_eq`: every `K`-linear form on `M_n(K)` is
  `Y ↦ tr(Z Y)` for some `Z`.
* `mem_sup_of_mem_traceDual_inf`: if `D` lies in the dual of
  `ϖ^a M_n(O) ∩ x⁻¹ ϖ^a M_n(O) x`, then
  `D ∈ ϖ^{1-a} M_n(O) + x⁻¹ ϖ^{1-a} M_n(O) x`. If not, a linear form
  `Y ↦ tr(Z Y)` takes values in `ϖ O` on the finitely generated right-hand
  side but not at `D`. Then `Z` lies in the duals of `ϖ^{1-a} M_n(O)` and of
  its conjugate, hence in `ϖ^a M_n(O) ∩ x⁻¹ ϖ^a M_n(O) x`, and `tr(D Z) ∈ ϖ O`,
  a contradiction.
* `mem_maximalIdealInField_of_forall`: if an additive character `ψ` of `K`
  is nontrivial on `O` and `ψ(c t) = 1` for all `c ∈ O`, then `t ∈ ϖ O`.
  Otherwise `t⁻¹ ∈ O`, and `c = c₀ t⁻¹` gives `ψ(c₀) = 1` for every `c₀ ∈ O`.
* `exists_scalar_mul_mem_inducingCore_of_intertwines`: let `n` be
  nonempty, `a ≥ 1`, let the reduction of `ζ ∈ M_n(O)` satisfy
  `IsRigidResidue`, and put `β = ϖ^{1-2a} ζ`. Suppose `x ∈ GL_n(K)` satisfies
  `ψ(tr(β x Y x⁻¹)) = ψ(tr(β Y))` for all `Y ∈ ϖ^a M_n(O)` with
  `x Y x⁻¹ ∈ ϖ^a M_n(O)`, where `ψ` is nontrivial on `O`. Then
  `x = z k` with `z ∈ Kˣ` scalar and `k ∈ inducingCore ζ hϖ a`.

## Proof of the criterion

Put `D = x⁻¹ β x - β`. For `Y` in `ϖ^a M_n(O) ∩ x⁻¹ ϖ^a M_n(O) x`, cyclicity
of the trace and the hypothesis give `ψ(tr(D cY)) = 1` for all `c ∈ O`, so
`tr(D Y) ∈ ϖ O`. By duality, `D = A + x⁻¹ B x` with `A`, `B` in
`ϖ^{1-a} M_n(O)`, that is, `x⁻¹ (β - B) x = β + A`. Multiplying by
`ϖ^{2a-1}` gives `x⁻¹ (ζ - ϖ^a B') x = ζ + ϖ^a A'` with `A'`, `B'` integral.
Both sides lie in the support set with `z = 1` and `u = 1`, and
`rigid_supportSet` applies to the conjugator `x`.

## Source

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192, Appendix A.1,
printed pp. 185–186. `henniart-herb-1995-induction`, SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.

The reference [Ge] of Henniart–Herb (bibliography, printed p. 190) is
P. Gérardin, *Cuspidal unramified series for central simple algebras over
local fields*, in *Automorphic Forms, Representations, and L-Functions I*,
Proc. Sympos. Pure Math. 33, Amer. Math. Soc., Providence, 1979, 157–170. This module does not use it; the citation is recorded from the
Henniart–Herb bibliography.
