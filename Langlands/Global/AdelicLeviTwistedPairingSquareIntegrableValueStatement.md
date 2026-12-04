# The Levi integral of square-integrable forms at `ω = 0` is their inner product

Module `Langlands.Global.AdelicLeviTwistedPairingSquareIntegrableValueStatement`, namespace
`Langlands.Global`. It states one proposition,
`LeviTwistedTruncatedInnerProductSquareIntegrableValueStatement`, and proves nothing. Imports:

- `Langlands.Global.AdelicLeviRegularizedTruncatedInnerProduct`, for the Levi integral
  `leviTwistedTruncatedInnerProduct`, the weighted form of
  `∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk`;
- `Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement`, for the four
  conditions on the maximal compact subgroup and, through its imports, Lapid's space `A^2_Q`
  (`IsSquareIntegrableInducedForm`), `halfModulusParameter` and the weighted inner product
  `inducedInnerProduct`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (printed page `n` is PDF page
  `n + 9`). §5.2, printed p.320: for square-integrable `φ`, `ψ` the regularized inner product
  `I(φ, ψ, T, 0)` equals `∫_{G \ G(𝔸)^1} φ · conj ψ`. Lapid derives this from the decomposition
  (8) (§5.1, printed p.317, citing Arthur 1980, Lemma 1.5, p.97) and the identity
  `∫_{P \ G(𝔸)^1} Λ^{T,P}φ · conj ψ · τ_P(H_P − T) = ∫_{P \ G(𝔸)^1} Λ^{T,P}φ · conj(Λ^{T,P}ψ_P) ·
  τ_P(H_P − T)`. He attributes the regularized inner product to H. Jacquet, E. Lapid and
  J. Rogawski, *Periods of automorphic forms*, J. Amer. Math. Soc. 12 (1999), 173–240, registered
  as `jacquet-lapid-rogawski-1999-periods`: §12, printed p.207, defines the bilinear form `B_G`
  as a sum over `P` of regularized integrals of `ψ_P · Λ^{T,P}φ_P · τ_P(H − T)`.
- J. Arthur, *An introduction to the trace formula* (2005), in the volume registered as
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` (PDF page = printed page + 12):
  Proposition 13.3 with (13.10) (pp.73–74), the decomposition (8) and its relative form.
- J. Arthur, *A trace formula for reductive groups II: applications of a truncation operator*,
  Compositio Math. 40 (1980), 87–121, registered as
  `arthur-1980-trace-formula-reductive-groups-II` (PDF page = printed page − 85): Lemma 1.4,
  printed pp.95–97 (rapid decay of truncated forms on Siegel sets), and Lemma 1.5, printed p.97
  (the decomposition (8)).

Provenance: derived. Lapid states the identity for `G` and the unweighted integral at `ω = 0`.
This proposition states it for the Levi component `M_Q` of a standard parabolic subgroup `Q`, in
the weighted forms of the Levi integral and of the inner product, with the `A_Q`-central exponents
`x = x' = ρ_Q` of forms in `A^2_Q`, and with a threshold for `T` that is uniform in all other data.

## The statement

`LeviTwistedTruncatedInnerProductSquareIntegrableValueStatement` quantifies over the same data as
`LeviTwistedTruncatedInnerProductSquareIntegrableConvergenceStatement`: `F`, `G`, `i`, `ν`, `hG`,
`hi`, a proof that `ν` is generic, `D`, `hρ`, and a subgroup `K` of `G(𝔸)` with the four
conditions of `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement` (`hK₀`, and `hK S` for
every standard index `S`); a closed matrix embedding `rho`, a smooth structure `hsmooth` and a
commutator datum `hcalc : AdelicDifferentialCommutator F G hsmooth`. It asserts that there is
`c₀ ∈ ℝ` such that, for

- every standard index `S` (the standard parabolic `Q`, `Δ_0^Q = S.roots`), Haar measure `μ_M`
  on `M_Q(𝔸)`, `n`, linear isomorphism `e : ℝⁿ ≃ X^*(Q) ⊗ ℝ` and continuous compactly
  supported `β : ℝⁿ → ℝ`;
- all `φ, ψ ∈ A^2_Q`, i.e. `IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc`
  for `Q`, its unipotent radical and its Levi component;
- every `T ∈ V T` with `c₀ < α(T)` for every simple relative root `α`,

the equality

`leviTwistedTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM T e β ρ_Q ρ_Q φ ψ 0 =
inducedInnerProduct K (hK S).isCompact (Q ⟶ G) (M_Q ⟶ Q) μM e β φ ψ`

holds, with `ρ_Q = halfModulusParameter F Q`. Written out, the left side is
`∑_{R ⊆ Q} ∫_K ∫_{(R ∩ M_Q)(F) \ M_Q(𝔸)} β(y(m)) · m^{−2ρ_Q} · Λ^{T,R}φ(mk) ·
conj(Λ^{T,R}ψ(mk)) · τ_R^Q(H_0(m) − T) dm dk` (the factor `e^{ω(H_R − H_Q)}` is `1` at `ω = 0`),
and the right side is `∫_K ∫_{M_Q(F) \ M_Q(𝔸)} β(y(m)) · δ_Q(m)^{−1} · φ(mk) · conj ψ(mk) dm dk`.
Here `y(m)` are the coordinates of `H_Q(m)` dual to `e`, and `m^{2ρ_Q} = δ_Q(m)`. Each integral
is `0` in Lean when its integrand is not integrable; the statement asserts the equality of these
values.

## Why it is true

The following outline explains the statement; it is not proved here. The module
`Langlands.Global.AdelicLeviTwistedPairingSquareIntegrableValueProof` proves it along these lines.
Write `W(g) = β(y(H_Q(g)))` for the weight on `G(𝔸)`.

- The weight `β(y(m)) m^{−2ρ_Q}` depends only on `H_Q(m)`; it is invariant under `M_Q(F)` and
  under left translation by `(R ∩ M_Q)(F)`.
- For `g ∈ G(𝔸)` and every `T`, the relative form of Arthur's partition (Arthur 2005, (13.10);
  in the Library `truncationCancellation` states it) gives
  `φ(g) = ∑_{R ⊆ Q} ∑_{δ ∈ R(F) \ Q(F)} Λ^{T,R}φ(δg) τ_R^Q(H_R(δg) − T)` for `φ` left invariant
  under `U_Q(𝔸) Q(F)`, with finitely many nonzero terms.
- *Absolute convergence of the mixed terms.* For every `R ⊆ Q` and `T` beyond a threshold, the
  mixed integral

  `∫_K ∫_{(R ∩ M_Q)(F) \ M_Q(𝔸)} |β(y(m))| · δ_Q(m)^{−1} · |Λ^{T,R}φ(mk)| ·
  τ_R^Q(H_0(m) − T) · |ψ(mk)| dm dk`

  is finite. The compact support of `β` confines `H_Q(m)` to a compact set, and `δ_Q(m)^{−1}`
  cancels the central behaviour `|φ(am) ψ(am)| = δ_Q(a) |φ(m) ψ(m)|` for `a ∈ A_Q`. Without the
  weight the integral diverges in general: already for `R = Q = G = 𝔾_m` and `φ = ψ = 1`, the
  truncation and the cutoff are trivial and the integral over `F^× \ 𝔸^×` is infinite. In the
  Siegel charts of `(R ∩ M_Q)(F) \ M_Q(𝔸)¹`, the truncated first form `Λ^{T,R}φ` decays rapidly
  in the `M_R`-direction (Arthur 1980, Lemma 1.4, pp.95–97). For `R ⊊ Q`, its orbits under `A_R` are
  combinations of the functions `a ↦ a^λ p(H_R(a))`, with the exponents `λ = μ + ρ_R` of `φ_R`.
  The real parts of the normalized exponents `μ` have strictly negative coefficients on the
  simple roots of `M_Q` outside `M_R` (Mœglin–Waldspurger I.4.11, p.74; Lapid, §6, proof of
  Lemma 6, p.322).
  The untruncated second form `ψ` has the local bound of a square-integrable form: at most
  `|a^{ρ_R}|` times a factor of moderate growth. The two factors `|a^{ρ_R}|`, one from the shift in
  `λ = μ + ρ_R` and one from the bound of `ψ`, cancel the modulus of the measure in the `A_R^Q`
  direction. The chart points where `τ_R^Q` is nonzero lie in a chamber of `A_R^Q` on which the
  simple roots of `M_Q` outside `M_R` are bounded below, and the integral over that chamber
  converges.
- *Unfolding on the ambient quotients.* Iwasawa decomposition at `Q` writes the weighted inner
  product as the integral of `W · φ · conj ψ` over `Q(F) \ G(𝔸)`. It also writes the mixed
  integral above as the integral of `|W · τ_R^Q(H_0 − T) · Λ^{T,R}φ · conj ψ|` over
  `R(F) \ G(𝔸)`. Insert the partition into the first integral. The absolute convergence lets
  one unfold the sums over `R(F) \ Q(F)`, which gives the sum over `R ⊆ Q` of the integrals of
  `W · τ_R^Q(H_0 − T) · Λ^{T,R}φ · conj ψ` over `R(F) \ G(𝔸)`.
- *Projection in each term.* On `R(F) \ G(𝔸)` the factors `W`, `τ_R^Q(H_0 − T)` and `Λ^{T,R}φ`
  are left invariant under `U_R(𝔸)`. Averaging over `U_R(F) \ U_R(𝔸)` therefore replaces `ψ` by
  its constant term `ψ_R`. Iwasawa decomposition at `R` and the splitting
  `M_R(𝔸) = A_R × M_R(𝔸)¹` reduce the term to integrals over the norm-one fibres
  `M_R(F) \ M_R(𝔸)¹`. There `∫ Λ^{T,R}φ · conj ψ_R = ∫ Λ^{T,R}φ · conj(Λ^{T,R}ψ)`, because
  `Λ^{T,R}` is an idempotent self-adjoint operator on these fibres and
  `Λ^{T,R}ψ = Λ^{T,R}ψ_R` (Lapid, p.320; in the Library `RelativeTruncationProjectionPairingStatement`).
- *Back to the Levi integral.* Iwasawa decomposition at `Q` turns the integral of
  `W · τ_R^Q(H_0 − T) · Λ^{T,R}φ · conj(Λ^{T,R}ψ)` over `R(F) \ G(𝔸)` into the `R`-term of the
  Levi integral at `ω = 0`, over `K × (R ∩ M_Q)(F) \ M_Q(𝔸)`.

## Scope

The statement identifies the value of the absolutely convergent Levi integral at `ω = 0`. The
convergence near `0` is `LeviTwistedTruncatedInnerProductSquareIntegrableConvergenceStatement`;
the continuation in `ω` is not part of this statement.
