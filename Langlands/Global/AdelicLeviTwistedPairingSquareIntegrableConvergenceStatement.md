# Convergence of the Levi integral of square-integrable forms near `ω = 0`

Module `Langlands.Global.AdelicLeviTwistedPairingSquareIntegrableConvergenceStatement`, namespace
`Langlands.Global`. It states one proposition,
`LeviTwistedTruncatedInnerProductSquareIntegrableConvergenceStatement`, and proves nothing.
Imports:

- `Langlands.Global.AdelicLeviRegularizedTruncatedInnerProduct`, for the convergence predicate
  `IsLeviTwistedTruncatedInnerProductConvergent` of the Levi integrals
  `∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk`;
- `Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement`, for the four
  conditions on the maximal compact subgroup and, through its imports, Lapid's space `A^2_Q`
  (`IsSquareIntegrableInducedForm`) and `halfModulusParameter`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (printed page `n` is PDF page
  `n + 9`). §2, printed p.311, (1): the exponents `E_P(φ)` are normalized by the half modulus.
  The summands of (1) are `e^{⟨λ, H_P(g)⟩} Q(H_P(g)) ψ(g)` with `ψ(ag) = δ_P(a)^{1/2} ψ(g)` for
  `a ∈ A_M`, so the exponent of the ordinary action of `A_P` is `λ + ρ_P`. §6, proof of Lemma 6,
  printed p.322: for a form in `A²_P`, every normalized exponent `μ` along a smaller parabolic
  subgroup is `∑_α c_α α` with `Re c_α < 0`, by Mœglin–Waldspurger I.4.11. §5.2,
  printed p.320: the integral `I(φ, ψ, T, ω)` converges if `Re(ω + E_P(φ) + E_P(ψ))` lies in the
  open negative cone `𝔞_{P,−}^*` for all `P`, and for square-integrable `φ`, `ψ` it is holomorphic
  near `ω = 0`. (The condition `Re λ − ρ_P ∈ 𝔞_{P,−}^*` of §5.1, printed p.318, concerns integrable
  forms, not square-integrable ones.)
- C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, Cambridge
  University Press, 1995, registered as `moeglin-waldspurger-1995-upper-bounds-constant-term`,
  I.4.11, printed p.74 (proof pp.74–77). Let `ξ` be a unitary character of the centre `Z_G` and
  `φ` an automorphic form with central character `ξ` (the space `A(G(k)\G)_ξ` of I.2.17,
  printed pp.37–38). Then `φ` is square-integrable modulo `Z_G`, in the sense of I.2.5, printed
  p.26, if and only if for every standard parabolic subgroup `P = MU` and every `π` in the
  cuspidal support `Π_0(M, φ)` of `φ` along `P`, `Re π = ∑_{α ∈ Δ_M} x_α α` with all `x_α < 0`,
  where `Δ_M` is the set of simple roots of `A_M` in `U`. Lapid applies the necessity direction
  to the forms of `A²_P`, on the Levi component (§6, proof of Lemma 6, printed p.322):
  every normalized exponent `μ` of such a form along a smaller parabolic subgroup has real part
  `∑ c_α α` over the simple roots of `M_P` outside the smaller Levi, with all `c_α < 0`. These
  are the signs of the normalized exponents `μ` in the outline below. The Library does not
  formalize I.4.11. For the forms of `IsSquareIntegrableInducedForm`, the theorem
  `hasNegativeRelativeExponentCoefficients_of_squareIntegrable` of the module
  `Langlands.Global.AdelicSquareIntegrableConstantTermOrbits` proves these signs: if `φ ∈ A²_I`
  and `Q ⊊ I`, every normalized exponent `μ` with a nonzero component in an exponent decomposition
  of the constant term `φ_Q` (`IsAutomorphicExponentDecomposition`) has strictly negative
  coefficients on the simple roots of `M_I` outside `M_Q`
  (`HasNegativeRelativeExponentCoefficients`). This is the form that the convergence proof uses.
- J. Arthur, *A trace formula for reductive groups II: applications of a truncation operator*,
  Compositio Math. 40 (1980), 87–121, registered as
  `arthur-1980-trace-formula-reductive-groups-II` (PDF page = printed page − 85), Lemma 1.4,
  printed pp.95–97, for the rapid decay of truncated forms on Siegel sets used in the outline
  below.

Provenance: derived. Lapid states holomorphy near `ω = 0`; this proposition isolates the
absolute convergence on a neighbourhood of `0` that underlies it, for the Levi component `M_Q`,
in the weighted form of the Levi integral, with the `A_Q`-central exponents `x = x' = ρ_Q` of
forms in `A^2_Q`, and with a threshold for `T` that is uniform in all other data.

## The statement

`LeviTwistedTruncatedInnerProductSquareIntegrableConvergenceStatement` quantifies over: `F`, `G`,
`i`, `ν`, `hG`, `hi`, a proof that `ν` is generic, `D`, `hρ`, and a subgroup `K` of `G(𝔸)` with
the four conditions of `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement` (`hK₀`, and
`hK S` for every standard index `S`); a closed matrix embedding `rho`, a smooth structure
`hsmooth` and a commutator datum `hcalc : AdelicDifferentialCommutator F G hsmooth`. It asserts
that there is `c₀ ∈ ℝ` such that, for

- every standard index `S` (the standard parabolic `Q`, `Δ_0^Q = S.roots`), Haar measure `μ_M`
  on `M_Q(𝔸)`, `n`, linear isomorphism `e : ℝⁿ ≃ X^*(Q) ⊗ ℝ` and continuous compactly
  supported `β : ℝⁿ → ℝ`;
- all `φ, ψ ∈ A^2_Q`, i.e. `IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc`
  for `Q`, its unipotent radical and its Levi component;
- every `T ∈ V T` with `c₀ < α(T)` for every simple relative root `α`,

there is a set `W ⊆ 𝔞_{0,ℂ}^* = (V T →ₗ[ℝ] ℂ)` with

- `c ⁻¹' W` open for every `m` and every `ℂ`-linear isomorphism `c : ℂ^m ≃ 𝔞_{0,ℂ}^*`;
- `0 ∈ W`;
- `IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK₀ hρ S.1 μM T e β ρ_Q ρ_Q φ ψ ω` for
  every `ω ∈ W`, where `ρ_Q = halfModulusParameter F Q`: for every `R ⊆ Q`, the integrand
  `β(y(m)) · m^{−2ρ_Q} · Λ^{T,R}φ(mk) · conj(Λ^{T,R}ψ(mk)) · e^{ω(H_R(m) − H_Q(m))} ·
  τ_R^Q(H_0(m) − T)` is integrable on `K × (R ∩ M_Q)(F) \ M_Q(𝔸)`.

## Why it is true

The following outline explains the statement; it is not proved here.

- The term `R = Q` does not depend on `ω`: its exponential factor is `e^{ω(H_Q − H_Q)} = 1`,
  and `τ_Q^Q = 1`. It contains the truncations `Λ^{T,Q}φ` and `Λ^{T,Q}ψ` of both forms in
  `M_Q`, which in general differ from `φ` and `ψ`. Its integrability uses only that `φ` and `ψ`
  are automorphic on `U_Q(𝔸) M_Q(F) \ G(𝔸)`, not their square integrability. For automorphic
  forms and `T` beyond a threshold, the rapid decay of truncated forms on Siegel sets (Arthur
  1980, Lemma 1.4, pp.95–97) makes every term `R ⊆ Q` of the Levi integral absolutely
  convergent when `Re ⟨ω, α^∨⟩` is sufficiently negative for all simple roots `α`. Such `ω`
  exist, and since the term `R = Q` is the same function for every `ω`, it is integrable at
  every `ω`. The Lean proof does this in `integrable_leviPairing_self_of_eq` of the module
  `Langlands.Global.AdelicLeviPairingSquareIntegrableKernel`.
- For `R ⊊ Q`, the weight `β(y(m)) m^{−2ρ_Q}` depends only on the `A_Q`-component of `m`,
  and the compact support of `β` confines that component to a compact set. It therefore
  suffices to bound the integrals over `(R ∩ M_Q)(F) \ M_Q(𝔸)¹` of
  `|Λ^{T,R}φ(m g)| |Λ^{T,R}ψ(m g)| e^{Re ω(H_R(m) − H_Q(m))} |τ_R^Q(H_0(m) − T)|`, uniformly for
  `g` in a compact set. Use the Siegel charts
  `m = n b x y κ` of this quotient: `n ∈ U_{R,Q}(𝔸)`, `b` in the relative positive split
  component `A_R^Q` of `R ∩ M_Q`, with coroot coordinates `y(b)` and root coordinates
  `t_β(b) = β(v(y(b)))` for the simple roots `β` of `M_Q` outside `M_R`, `x` in a chamber of the
  Siegel torus of `M_R`, `y` in a compact subset of `M_R(𝔸)` and `κ` in a compact subgroup.
  - *Cutoff.* The projection of the height to `𝔞_R` is `H_R(m) = v(y(b)) + H_R(y κ)`. Where
    `τ_R^Q(H_0(m) − T) ≠ 0`, one has `β(H_R(m) − T_R) > 0` for every such `β`. Since `y κ` stays
    in a compact set, the compact contribution `H_R(y κ)` and `T` give a common lower bound
    `t_β(b) ≥ −M`. The cutoff is therefore at most the indicator of the chamber
    `{t_β(b) ≥ −M for all β}`, which can also contain points where the cutoff vanishes. On
    the chart the factor `e^{Re ω(H_R(m) − H_Q(m))}` is at most `e^E e^{∑_α s_α y_α(b)}`, with
    `s_α = Re ⟨ω, α̌_R − (α̌_R)_Q⟩` for the projected coroots `α̌_R`.
  - *Exponents.* The constant term of `φ` along `R` is a finite sum of `A_R`-finite pieces whose
    exponents for the ordinary action of `A_R` are `λ = μ + ρ_R`, with normalized exponents `μ`
    (Lapid, §2, (1), p.311). Square integrability forces
    `Re μ = ∑_{α ∈ Δ_R^Q} c_α α` with all `c_α < 0` (Mœglin–Waldspurger I.4.11, p.74; Lapid, §6,
    proof of Lemma 6, p.322). Since `Λ^{T,R}` commutes with translation by `A_R`, the orbits
    `a ↦ Λ^{T,R}φ(a z)` are combinations `∑_j Λ^{T,R}φ(a_j z) ℓ_j(a)` of finitely many
    functions `ℓ_j` on `A_R`. For a point `x_b ∈ A_R` with the image of `b`, and on the chamber,
    `∑_j |ℓ_j(x_b)| ≤ |x_b^{ρ_R}| (1 + ∑_α |y_α(b)|)^n e^{∑_β D_β t_β(b)} G(M)` with
    `D_β < 0`. The same holds for `ψ`, with exponents `D'_β < 0`.
  - *The `M_R`-direction.* The coefficients `Λ^{T,R}φ(a_j x y κ g)` no longer involve `b`. For
    `T` beyond a threshold they decay rapidly in `x` (Arthur 1980, Lemma 1.4, pp.95–97), which
    gives an integrable function of `x` against the modulus of the Siegel torus of `M_R`.
  - *The `A_R^Q`-direction.* The two half-modulus factors `|x_b^{ρ_R}|`, one from each form,
    cancel the inverse Iwasawa modulus of `b`. What remains in `b` is at most a constant times
    the indicator of the chamber times
    `e^{∑_β (D_β + D'_β) t_β(b) + ∑_α s_α y_α(b)} (1 + ∑_α |y_α(b)|)^N`. Since
    `D_β + D'_β < 0`, this majorant is integrable over `A_R^Q` when all `|s_α|` are at most some
    `ε > 0`. This holds when the real part of `ω` is small on the finitely many vectors
    `α̌_R − (α̌_R)_Q`. These conditions define a neighbourhood of `0` that is open in every
    linear coordinate system. This is the convergence condition of Lapid, §5.2, p.320, near
    `ω = 0`.

## Scope

The statement asserts absolute convergence on some neighbourhood of `ω = 0`; it does not
identify the value of the integral or its continuation.
