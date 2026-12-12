# The half-sum of an adapted positive system on the split component

Module `Langlands.Representation.RealReductive.ParabolicCartanRho`.

Let `P = MAN` be a parabolic pair whose split component `𝔞 = P.splitPart` is `𝔥 ∩ 𝔭` for a
θ-stable Cartan subalgebra `𝔥` (hypothesis `hSplit`), and let `Φ` be a positive system of the
roots of `(𝔤_ℂ, 𝔥_ℂ)` adapted to `P`: every root of `Φ` that is not imaginary has positive real
part at the regular element `H₀` of `𝔞`.

## Definitions

- `ParabolicPair.splitToCartan`: the inclusion `𝔞 ⊆ 𝔥` as a linear map.
- `ParabolicPair.restrictedRoot β`: the real form `Y ↦ Re β(Y)` on `𝔞`.
- `ParabolicPair.lieNilradicalAd H`, `lieNilradicalEquiv`: `ad H` on the nilradical `𝔫` viewed
  as a subspace of `𝔤`, and the identification of that subspace with `P.nilradical ⊆ 𝔸`.

## Main results

- `ParabolicPair.sum_cartanRoot_splitToCartan`: for `Y ∈ 𝔞`,
  `∑_{β ∈ Φ} β(Y) = 2 ρ_P(Y)`, where `ρ_P` is the half-sum of the positive restricted roots with
  multiplicities (`P.rho`).
- `ParabolicPair.rhoFunctional_splitToCartan`: equivalently `ρ_Φ(Y) = ρ_P(Y)` for `Y ∈ 𝔞`.
- `ParabolicPair.range_baseChange_eq_biSup`: the complexified nilradical `𝔫_ℂ` is the sum of the
  root spaces `𝔤_β` of the nonimaginary roots `β ∈ Φ`.

This is the compatibility of `ρ` with an ordering of the roots of `(𝔤, 𝔥)` adapted to `𝔞` used
in Wallach 1988, 7.4.8, printed p. 248.

## Auxiliary results

- `mem_biSup_of_mem_eigenspace`: if a module is the sum of submodules `W i`, each inside the
  eigenspace of `D` for `ev i`, an eigenvector of `D` for `c` lies in the sum of the `W i` with
  `ev i = c`.
- `exists_forall_mem_apply_ne_zero`: finitely many nonzero functionals on a real vector space
  have a common point where none vanishes.
- `rootSpace_le_nilradical_of_pos`: a restricted root space for a form positive at `H₀` lies in
  the nilradical.
- `cartanRoot_splitToCartan`: roots take real values on `𝔞`; `restrictedRoot_pos`: the
  nonimaginary roots of `Φ` restrict to forms positive at `H₀`.
- `lie_parts_of_mem_cartanRootSpace`: the real and imaginary parts of a root vector for `β` are
  restricted root vectors for `Re β|_𝔞`.
- `cartanRootSpace_le_range`, `one_tmul_mem_biSup`: the two inclusions of
  `range_baseChange_eq_biSup`.
- `trace_lieNilradicalAd`, `trace_splitAdComplex_restrict_range`: `Tr(ad Y | 𝔫) = 2 ρ_P(Y)` and
  the same on `𝔫_ℂ`; `sum_nonimaginary_cartanRoot_splitToCartan`: the nonimaginary roots of `Φ`
  sum to `2 ρ_P` on `𝔞`.

## Proof

The trace of `ad Y` on `𝔫_ℂ` is computed in two ways. It equals the trace of `ad Y` on `𝔫`,
which is `2 ρ_P(Y)` (`trace_nilradicalAd`). On the other hand `𝔫_ℂ` is the direct sum of the
one-dimensional root spaces `𝔤_β` of the nonimaginary `β ∈ Φ`, on which `ad Y` acts by `β(Y)`;
so the trace is the sum of those `β(Y)`, and the imaginary roots vanish on `𝔞`.

For `𝔤_β ⊆ 𝔫_ℂ`, the real and imaginary parts of a root vector are restricted root vectors for
`Re β|_𝔞`, which is positive at `H₀`, so they lie in `𝔫`. For `𝔫 ⊆ ⊕ 𝔤_β`, choose `H₁ ∈ 𝔞` at
which no difference of distinct restricted forms of roots vanishes
(`exists_forall_mem_apply_ne_zero`). A restricted root vector `X ∈ 𝔤_α` with `α` positive gives
an eigenvector `1 ⊗ X` of `ad(1 ⊗ H₁)` with eigenvalue `α(H₁)`. Since `𝔤_ℂ` is the sum of `𝔥_ℂ`
and the root spaces, `1 ⊗ X` lies in the sum of the eigenspaces with that eigenvalue
(`mem_biSup_of_mem_eigenspace`), that is in the sum of the `𝔤_β` with `β` restricting to `α`;
such `β` are nonimaginary and, by positivity at `H₀`, belong to `Φ`.
