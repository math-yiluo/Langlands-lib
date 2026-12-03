# The cone of the twisted integrals of truncated forms

Module `Langlands.Global.AdelicTwistedPairingCone`.

Lapid (*On Arthur's asymptotic inner product formula of truncated Eisenstein series*, 2011, §5.2,
p.320) defines, for `φ ∈ 𝒜_P`, a simplicial cone `C` of `𝔞_P^G` and a parameter `ω`, the integral
`I_P(φ, ψ, χ_C, T, ω)` as the sum over the standard parabolic subgroups `Q ⊆ P` of the integrals over
`Q(F) \ G(𝔸)¹` of

`Λ^{T,Q}φ(x) · conj(Λ^{T,Q}ψ(x)) · e^{⟨ω, H_Q(x)⟩} · τ_Q^P(H_Q(x) − T) · χ_C(H_P(x) − T)`.

For `χ_C = τ̂_P` these integrals converge when `Re ω` is sufficiently negative, as Lapid states for
the analogous integral `I_G`. This module proves the elementary facts behind that convergence: where
the cut-off `τ_Q^P τ̂_P` lives, how `ω` behaves on the projected coroots, the parameter region, and
the reduction of `Λ^{T,Q}φ` to the constant term `φ_Q`. (`τ_Q^P` and `τ̂_P` only depend on the
projections of their argument to `𝔞_Q^P` and `𝔞_P^G`, so they may equally be evaluated at
`H_0(x) − T`, as the truncation characters `tau` and `tauHat` do.)

## The support of the cut-off

* `ArthurCombinatorics.weightCoordinate_pos_of_tau_tauHat` (abstract root pairing with a base):
  for `Θ_Q ⊆ Θ_P ⊆ S` inside the base, if `τ_Q^P(H) ≠ 0` and `τ̂_P^S(H) ≠ 0`, then
  `ϖ^S_k(H) > 0` for every `k ∈ S ∖ Θ_Q`.
  For `k ∉ Θ_P` this is the condition `τ̂_P^S(H) ≠ 0` itself. For `k ∈ Θ_P ∖ Θ_Q` the condition
  `τ_Q^P(H) ≠ 0` makes the simple roots of `Θ_P ∖ Θ_Q` positive on `H_Q` (the simple roots of `Θ_Q`
  vanish there), so the weight `ϖ^{Θ_P}_k(H_Q)` is positive (Library `weightCoordinate_pos`). It
  equals `ϖ^{Θ_P}_k(H)` (`weightCoordinate_levelProjection`) and is at most `ϖ^S_k(H)` because the
  weights of `S ∖ Θ_P` are nonnegative on `H` (`weightCoordinate_le_of_subset`).
* `ArthurRelative.weight_pos_of_tau_tauHat` is the same statement for standard parabolic subgroups
  `Q ⊆ P` of `G` (`SQ = Δ_0^Q ⊆ SP = Δ_0^P`), with the truncation characters `tau` and `tauHat` and
  the weights `weight … Δ_0 α` of `G`: on the support of `τ_Q^P τ̂_P` every weight `ϖ_α`,
  `α ∈ Δ_0 ∖ SQ`, is positive. The relative component in `𝔞_Q^G` is
  `H_Q − H_G = ∑_{α ∈ Δ_0 ∖ SQ} ϖ_α(H) (α^∨)_Q`, where `H_G` is the projection onto `𝔞_G`.
  On the support of the cut-off this relative component lies in the positive orthant.

## The projected coroots

* `ArthurCombinatorics.apply_levelProjection_coroot_le`: if a real linear form `f` is `≤ 0` on the
  coroots of `Θ`, then `f((α_k^∨)_Θ) ≤ f(α_k^∨)` for every simple root `k ∉ Θ`. Indeed
  `(α_k^∨)_Θ = α_k^∨ − ∑_{j ∈ Θ} ϖ^Θ_j(α_k^∨) α_j^∨` (`levelProjection_apply`), and the
  coefficients `ϖ^Θ_j(α_k^∨)` are `≤ 0` (`weightCoordinate_coroot_nonpos`).
* `ArthurRelative.levelProjection_realCoroot` identifies the projection `(α^∨)_Q` of the coroot of
  a simple root in `𝔞_0` with the projection of the coroot of the root pairing.
* `ArthurRelative.re_apply_levelProjection_realCoroot_le`: for `ω ∈ Hom_ℝ(𝔞_0, ℂ)` with
  `Re ω(β^∨) ≤ 0` for `β ∈ SQ`, `Re ω((α^∨)_Q) ≤ Re ω(α^∨)` for every simple root `α ∉ SQ`
  (apply the previous item to `f = Re ω` on the coroot span).

## The parameter region

* `ArthurTruncation.negativeCorootParameters ν D C`: the set of `ω ∈ 𝔞_{0,ℂ}^* = Hom_ℝ(𝔞_0, ℂ)`
  with `Re ω(α^∨) < −C` for every `α ∈ Δ_0`. By the previous section such an `ω` (with `C ≥ 0`)
  also satisfies `Re ω((α^∨)_Q) < −C` for every standard parabolic `Q` and every `α ∉ Δ_0^Q`.
* `isOpen_preimage_negativeCorootParameters`: its preimage under any complex linear isomorphism
  `ℂ^n ≃ 𝔞_{0,ℂ}^*` is open (a finite intersection of open half-spaces).
* `negativeCorootParameters_nonempty`: it contains `−(|C| + 1) ∑_{α ∈ Δ_0} ϖ_α`, because
  `ϖ_β(α^∨) = δ_{βα}` (Library `weight_coroot`).

## Truncating a form or its constant term

* `ArthurTruncation.constantTerm_eq_standardFamily_constantTerm`: the constant term along
  `Δ_0^P = S` used by the truncation operators is the constant term of the canonical standard
  parabolic family `StandardParabolicFamily.ofMaximalSplitTorus`.
* `ArthurTruncation.relativeTruncation_familyConstantTerm`: for `SQ ⊆ SP` and a continuous `φ`
  that is left invariant under `U_P(𝔸) M_P(F)` (the subgroup `parabolicQuotientSubgroup` of `P`),
  `Λ^{T,Q}(φ_Q) = Λ^{T,Q}φ`. The operator `Λ^{T,Q}` only involves the constant terms `φ_R` along
  standard `R ⊆ Q`, and `(φ_Q)_R = φ_R` by the Library theorem
  `constantTerm_constantTerm_of_le_of_rationalParabolicInvariant` (transitivity of constant terms),
  whose invariance hypothesis follows from that of `φ` along `P ⊇ R`.

In Lapid's integral the form `φ` is automorphic for `P`, not for `Q`; this identity lets one replace
`Λ^{T,Q}φ` by the relative truncation of `φ_Q`, which is automorphic for `Q`.
