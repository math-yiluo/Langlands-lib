# The integrand of `I_Q` at translated points

Module `Langlands.Global.AdelicTwistedPairingLeviSplitting`, namespace
`Langlands.Global.ArthurTruncation`.

## Purpose

For standard parabolic subgroups `R ⊆ Q` (`Δ_0^R = SR ⊆ SQ = Δ_0^Q`), the integrand of the
`R`-term of Lapid's integral `I_Q(φ, ψ, τ̂_Q, T, ω)` (Lapid, *On Arthur's asymptotic inner product
formula of truncated Eisenstein series*, 2011, §5.2, p.320) is

`F(x) = Λ^{T,R}φ(x) · conj(Λ^{T,R}ψ(x)) · e^{ω(H_R(x))} · τ_R^Q(H_0(x) − T) · τ̂_Q(H_0(x) − T)`

(`twistedPairingIntegrand`). Removing `β(y(m)) m^{-(x + x̄')}` from the corresponding term
of the weighted full-Levi integral gives the kernel

`κ(z, g) = Λ^{T,R}φ(z g) · conj(Λ^{T,R}ψ(z g)) · e^{ω(H_R(z) − H_Q(z))} · τ_R^Q(H_0(z) − T)`

(`leviPairingKernel`, module `Langlands.Global.AdelicLeviTwistedPairingConvergence`). The module
proves three pointwise identities between them. They are elementary consequences of the
definitions and of the properties of the projections `H ↦ H_R`
(`ArthurRelative.levelProjection`) and of the cut-off functions; the Library uses them for the
factorization of `I_Q` through the Levi integral.

## Statements

* `twistedPairingIntegrand_mul_of_height_add`. Let `z, g ∈ G(𝔸)` and `v ∈ 𝔞_G` with
  `H_0(z g) = v + H_0(g)`, and suppose `Λ^{T,R}φ(z g) = c₁ Λ^{T,R}φ(g)`,
  `Λ^{T,R}ψ(z g) = c₂ Λ^{T,R}ψ(g)`. Then `F(z g) = c₁ c̄₂ e^{ω(v)} F(g)`. Proof: the projection
  to `𝔞_R` fixes `v` (`ArthurRelative.levelProjection_eq_self`), `τ_R^Q` only involves the roots
  of `SQ ∖ SR` evaluated on the projection to `𝔞_R` (`ArthurRelative.tau_eq`), and these roots
  vanish on `v`; `τ̂_Q` is invariant under `𝔞_G` (`tauHat_add_of_mem_rootAnnihilator`).
* `twistedPairingIntegrand_mul_compact`. For `z ∈ G(𝔸)` and `k ∈ K`,
  `F(z k) = κ(z, k) · e^{ω(H_Q(z))} · τ̂_Q(H_0(z) − T)`. Proof: `H_0(z k) = H_0(z)`
  (`IsIwasawaCompact.height_mul_right`), and
  `e^{ω(H_R)} = e^{ω(H_R − H_Q)} e^{ω(H_Q)}`.
* `leviPairingKernel_mul_of_height_add`. Let `z₀, z, g ∈ G(𝔸)` and `v ∈ 𝔞_Q` with
  `H_0(z₀ z) = v + H_0(z)`, and suppose `Λ^{T,R}φ(z₀ z g) = c₁ Λ^{T,R}φ(z g)`,
  `Λ^{T,R}ψ(z₀ z g) = c₂ Λ^{T,R}ψ(z g)`. Then `κ(z₀ z, g) = c₁ c̄₂ κ(z, g)`. Proof: the
  projections to `𝔞_R` and to `𝔞_Q` both fix `v`, so `H_R − H_Q` does not change, and `τ_R^Q`
  does not see `v` as in the first statement.
