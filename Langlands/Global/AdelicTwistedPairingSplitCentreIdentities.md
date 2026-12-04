# The integrand of `I_Q` in the coordinates `G(𝔸) = U_Q(𝔸) M_Q(𝔸) K`

Module `Langlands.Global.AdelicTwistedPairingSplitCentreIdentities`, namespaces
`Langlands.Global.AdelicGroupPoints` and `Langlands.Global.ArthurTruncation`.

## Purpose

Let `R ⊆ Q` be standard parabolic subgroups (`Δ_0^R = SR ⊆ SQ = Δ_0^Q`) and `φ`, `ψ` continuous
functions on `U_Q(𝔸) M_Q(F) \ G(𝔸)` on which the split centre `A_Q` of `M_Q(𝔸)`
(`RestrictionSplitCentre.canonicalSubgroup`) acts by `a ↦ a^x`, `a ↦ a^{x'}`:
`φ(a g) = a^x φ(g)`, `ψ(a g) = a^{x'} ψ(g)`. The module computes the integrand `F` of the
`R`-term of Lapid's integral `I_Q(φ, ψ, τ̂_Q, T, ω)` (`twistedPairingIntegrand`; Lapid, *On
Arthur's asymptotic inner product formula of truncated Eisenstein series*, 2011, §5.2, p.320)
under central translations and at the points `m k`, `m ∈ M_Q(𝔸)`, `k ∈ K`. These are the
pointwise identities behind the factorization of `I_Q` through the Levi integral (Lapid 2011,
§7, p.324).

The statements are written in the canonical standard parabolic family
(`StandardParabolicFamily.ofMaximalSplitTorus`), with `Q` the index of `SQ`; `M_Q`, `Q`, their
maps and the split component of `M_Q` are those of the family. The group `G` has a split
component `a₀ : A₀ → G` that factors through the maximal split torus, with central points
`z(y)` and central coordinates `Y_G(g)`, `y ∈ ℝ^m`, for a basis `b` of `𝔞_G`
(`SplitCentreCoordinates.centralPoint`, `centralCoordinate`); `c_r = b_r` as vectors of `𝔞_0`.
`E`, `Θ` and `ex` are `centralFactor`, `coneWeight` and `coneExponent` of the module
`Langlands.Global.AdelicSplitComponentConeWeight`, and `κ` is `leviPairingKernel`.

## Central points

* `AdelicGroupPoints.parameterPower_mul_conj_mul_cexp`: for a point `u` of `P(𝔸)` with logarithm
  `L`, `u^x · conj(u^{x'}) · e^o = e^{⟨x + x̄', L⟩ + o}` (`conj_parameterPower`).
* `sum_smul_basis_mem_rootAnnihilator`: the vectors `∑_r y_r b_r` lie in `𝔞_G`.
* `exists_canonical_lift_centralPoint`: the central point `z(y)` is the image of some `a ∈ A_Q`
  with `H_Q(a) = (∑_r y_r b_r)_Q` and `a^{ρ_Q} = 1`. Proof: `z(y)` lies in the split centre of
  `G(𝔸)` (`centralPoint_mem_canonicalSubgroup`), so
  `StandardParabolicFamily.exists_canonical_lift_of_central` gives `a`; its logarithm is the
  image of its height (`characterLog_eq_toCharacterDual_height`), and
  `H_0(z(y)) = ∑_r y_r b_r` (`height_centralPoint`).
* `cexp_halfModulus_central`: `e^{⟨ρ_Q, w_Q⟩} = 1` for `w = ∑_r y_r b_r`.
* `twistedPairingIntegrand_centralPoint_mul`: `F(z(y) g) = E(y) F(g)`. Proof: with `a` as above,
  `Λ^{T,R}φ(z(y) g) = a^x Λ^{T,R}φ(g)` and the same for `ψ`
  (`relativeTruncation_canonical_mul_family`), and `H_0(z(y) g) = w + H_0(g)`
  (`height_centralPoint_mul`); then `twistedPairingIntegrand_mul_of_height_add` gives the factor
  `a^x conj(a^{x'}) e^{ω(w)} = E(y)`.

## The split component of `M_Q`

* `parameterPower_mul_leviPairingKernel_positivePointMap_mul`: for a positive point `b'` of
  the split component of `M_Q`, `m ∈ M_Q(𝔸)` and `g ∈ G(𝔸)`, the product
  `m^{−(x + x̄')} κ(m, g)` has the same value at `b' m` and at `m`. Proof: `b' ∈ A_Q`, its height
  is additive with a vector of `𝔞_Q` (`exists_height_canonical_mul_family`), and the truncated
  forms are eigenfunctions (`relativeTruncation_canonical_mul_family`), so
  `κ(b' m, g) = b'^x conj(b'^{x'}) κ(m, g)` (`leviPairingKernel_mul_of_height_add`); the factor
  cancels against `b'^{−(x + x̄')}`.

## The splitting at `m k`

`inverseModulus_mul_twistedPairingIntegrand_eq`. For `m ∈ M_Q(𝔸)` and `k ∈ K`,

`δ_Q(m)⁻¹ · F(m k) · θ(Y_G(m k)) / E(Y_G(m k)) = Θ(Y(m)) · (m^{−(x + x̄')} κ(m, k))`,

where `Y(m) ∈ ℝ^n` are the coordinates of `H_Q(m)` and `θ` is any function on `ℝ^m`. Proof: put
`H = H_0(m)`. Then `δ_Q(m)⁻¹ = e^{⟨−2ρ_Q, H⟩}` (`ofReal_inverseModulus` and
`characterLog_eq_toCharacterDual_height`), `F(m k) = κ(m, k) e^{ω(H_Q)} τ̂_Q(H − T)`
(`twistedPairingIntegrand_mul_compact`), and the central coordinates `y = Y_G(m k)` satisfy
`∑_r y_r c_r = H_G` (`levelProjection_height_eq_sum_centralCoordinate`, since
`H_0(m k) = H_0(m)`). With `cexp_halfModulus_central` the statement is `coneWeight_splitting`.
