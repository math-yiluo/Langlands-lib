# The local factorization of the regularized inner integrals

The module `RationalSemistandardWavePacketWeakLocalFactorization` states
`CommonLeviRegularizedWeakLocalFactorizationStatement`, the local form of Waldspurger's
assertion (8) in the proof of Proposition VI.4.1(ii) (printed pp. 311–313). It does not prove
it. The module `RationalSemistandardWavePacketWeakLimitReduction` proves that this statement
implies `CommonLeviRegularizedWeakLimitStatement` of
`RationalSemistandardWavePacketWeakRegularization`, the bound and the limit of the inner
integrals.

## The objects

As in `RationalSemistandardWavePacketWeakRegularization.md`,
`Y(ω, ε) = commonLeviRegularizedWeakInner C Q hK τ t q hFactor ε v m ω` is the inner integral
`∫_{U'} δ_{P̄'}(m_{P̄'}(u))^ε μ(ω) W(u, ω) du` over the radical `U' = radical q`, with the
weak term `W(u, ω) = (ρ(u) E^G_P ψ_ω)^w_{P̄'}(m)`. The orbit `O` is
`GlobalForm.OrbitPoint a ha mu t`, with the measure
`GlobalSynthesis.componentOrbitMeasure a ha mu hindex t`. The limit function is

`L(ω) = sourceWeylScale hG C.presentation hK t.1 • semistandardWeylConjugacySum i t.1.toLevi
q.toLevi (C.centralizer_le t.1) (fun w => constantTermWeylOrbit C (lift w) v ω 1 m)`,

in Waldspurger's notation `γ(G|M) c(G|M)² Σ_{s ∈ W(G|M)} E^M_M[(°c_{P'|P}(s, ω)ψ_ω)(1, 1)](m)`.
It is the limit in `CommonLeviRegularizedWeakLimitStatement`.

## The statement

`CommonLeviRegularizedWeakLocalFactorizationStatement` has the hypotheses of
`CommonLeviRegularizedWeakLimitStatement`: `IsGenericCocharacter i ν`, `IsClosedSubgroup ρ`,
`WeakExpansion.IsSpecialVertexCompact ν hi K`, `SourceCompactCompatibility`,
`∀ p, SourceLeviQuotientHaar a mu p`, `ComponentSchwartzMembershipStatement`, a unit `τ`
with `τⁿ → 0`, a component `t`, an index `q` with `q.levi = t.1.levi`,
`LeviNormalizationMatches hG a ha mu C.presentation t (C.normalization t)`, a system `lift` of
compact Weyl lifts with `liftClass (lift w) = w` for every class `w` of the Weyl conjugacy
quotient `SemistandardWeylConjugacyQuotient i t.1.toLevi q.toLevi (C.centralizer_le t.1)`
(finite by `hG.finite_relativeWeylGroup i hi`), a proof `hFactor` of
`OppositeIwasawaFactorization (C.presentation q) K`, a section `v` and a point `m` of
`levi q`. It also takes a point `ω₀` of the orbit, and asserts that there are a neighbourhood
`N₀` of `ω₀` in `O`, a real `ε₀ > 0`, a natural number `n`, functions
`ζ_k, y_k : O → ℝ → ℂ` for `k < n` and a real `c` such that:

1. each `(ω, ε) ↦ y_k(ω, ε)` is continuous on `N₀ × [0, ε₀[`;
2. `‖ζ_k(ω, ε)‖ ≤ c` for every `k`, every `ω ∈ N₀` and every `ε ∈ ]0, ε₀[`;
3. at almost every `ω ∈ N₀`, `ζ_k(ω, ε) → 1` as `ε → 0⁺` for every `k`;
4. at almost every `ω ∈ N₀`, `Y(ω, ε) = Σ_k ζ_k(ω, ε) y_k(ω, ε)` for every `ε ∈ ]0, ε₀[`;
5. at almost every `ω ∈ N₀`, `Σ_k y_k(ω, 0) = L(ω)`.

The almost-everywhere clauses are for the orbit measure, restricted to `N₀` by the
implication `ω ∈ N₀ → …`. The functions `ζ_k` and `y_k` are arbitrary; only their values on
`N₀ × ]0, ε₀[` (for `ζ_k`) and on `N₀ × [0, ε₀[` (for `y_k`) matter.

Clauses 1, 2 and 4 give an almost-everywhere bound of `Y` after shrinking the neighbourhood
and the `ε` interval: on a compact neighbourhood `U ⊆ N₀` of `ω₀` and for `0 < ε ≤ ε₀/2`, each
`y_k` is bounded, so `Y`, which equals the finite sum of clause 4 at almost every `ω ∈ U`, is
bounded there. Clause 4 is needed for this; clauses 1, 2, 3 and 5 alone say nothing about `Y`.
Clauses 1, 3, 4 and 5 give the almost-everywhere limit of `Y` as `ε → 0⁺`. The content of the
statement beyond the bound and the limit near `ω₀` is that the factors `y_k` extend jointly
continuously to `ε = 0`, while the bounded factors `ζ_k` may behave differently according to
the direction in which `(ω, ε)` approaches a point of `O × {0}`. Waldspurger's `ζ` below, for
instance, tends to `1` as `ε → 0⁺` at a point off finitely many hyperplanes, while on such a
hyperplane `⟨λ, α̌⟩ = 0` the factor `⟨λ, α̌⟩^{n(α)/2}` of its numerator vanishes for every `ε`.
The statement therefore does not ask `Y` to extend continuously to `ε = 0`; it may do so in
particular cases, for instance for the zero section, where `Y = 0`.

## Waldspurger's argument

Waldspurger (pp. 311–313) fixes `s ∈ W(G|M)` and `ω ∈ O`, and writes
`ψ_{ω⊗χ} = Σ_i φ_i(χ)(v_i ⊗ v̌_i)` for every `χ ∈ Im X(M)`, with finitely many `v_i`, `v̌_i`
and smooth functions `φ_i` on `Im X(M)`, so that
`Y_s(ω ⊗ χ, ε) = Σ_i φ_i(χ) Y_s(v_i, v̌_i, χ, ε)`. Let `Z ⊂ Im X(M)` be the union of the pole
sets of the three intertwining-operator families `χ ↦ J_{P̄'|s·P}(s(ω ⊗ χ))`,
`χ ↦ J_{P'|s·P}(s(ω̌ ⊗ χ⁻¹))` and `χ ↦ J_{P'|P̄'}(s(ω ⊗ χ))`, a closed null set (p. 311). For
fixed `v` and `v̌` and for `χ ∉ Z` and `ε > 0`, Proposition IV.2.1 gives (9):

`Y_s(v, v̌, χ, ε) = γ(G|M)⁻¹ μ(ω ⊗ χ) ⟨(J_{P'|P̄'}[s(ω ⊗ χ) ⊗ δ^ε_{P̄'}] v[χ])(1), ě[χ]⟩`.

He then studies `Y_s(v, v̌, ·, ·)` near a point `(χ, 0)`; after replacing `ω` by `ω ⊗ χ`,
near `(1, 0)`, in the chart `λ ↦ ω_λ = ω ⊗ χ_λ` from a neighbourhood of `0` in `i a*_M`.

He chooses even integers `n(α)`, for `α ∈ Σ_red(P)`, so that
`[Π_α ⟨λ, α̌⟩^{-n(α)}] μ(ω_λ)` is holomorphic and nonzero near `0`; as in the proof of
Corollary V.2.3, the operators `J_{P̄'|s·P}(sω_λ) ⊗ J_{P'|s·P}(sω̌_{-λ})` and
`J_{P'|P̄'}(sω_λ)`, multiplied by `Π_α ⟨λ, α̌⟩^{n(α)/2}`, are holomorphic near `0`. Since
`sω_λ ⊗ δ^ε_{P̄'} = sω_{λ + 2ε s⁻¹ρ}` with `ρ = ½ Re(δ_{P̄'})`, he puts

`ζ(λ, ε) = Π_{α ∈ Σ_red(P)} ⟨λ, α̌⟩^{n(α)/2} ⟨λ + 2ε s⁻¹ρ, α̌⟩^{-n(α)/2}`

and obtains a neighbourhood `U` of `0`, an `ε₀ > 0` and a continuous function `y` on
`U × ]-ε₀, ε₀[` with `Y_s(v, v̌, χ_λ, ε) = ζ(λ, ε) y(λ, ε)` on `U × ]0, ε₀[`. For real `ε` and
imaginary `λ` one has `|⟨λ, α̌⟩| ≤ |⟨λ + 2ε s⁻¹ρ, α̌⟩|`, so `|ζ| ≤ 1`; this gives the bound,
the first half of (8). Off `Z`, letting `ε → 0` in (9) gives (10), and IV.3 (4) together with
`μ(ω ⊗ χ) = γ(G|M)² c(G|M)² j(ω ⊗ χ)⁻¹` identifies the limit with
`γ(G|M) c(G|M)² E^M_M[(°c_{P'|P}(s, ω ⊗ χ)ψ_{ω⊗χ})(1, 1)](m)`, the second half of (8).

The statement collects these facts without the chart, near a base point `ω₀`. The index `k`
runs over the pairs `(s, i)`; `ζ_k` is Waldspurger's `ζ` for `s` at `ω₀`, and `y_k` is `φ_i`
times his `y` for `(s, v_i, v̌_i)`, both read on `O` through the chart at `ω₀`. The chart is a
homeomorphism from a neighbourhood of `0` onto a neighbourhood of the base point: `i a*_M`
covers the unitary unramified characters by a local homeomorphism, and these characters cover
the orbit with the finite stabilizer of the base point as fibre. Clause 2 holds with `c = 1`.
In clause 3, `ζ(λ, ε) → 1` as `ε → 0⁺` whenever `⟨λ, α̌⟩ ≠ 0` for every `α` with `n(α) > 0`,
which fails only on finitely many hyperplanes, a null set. By (6), `Y(ω, ε) = Σ_s Y_s(ω, ε)`,
so clause 4 is the sum of Waldspurger's factorizations over `s` and `i`. He first obtains each
of them for `λ ∈ U` with `χ_λ ∉ Z`; for each fixed `ε ∈ ]0, ε₀[` both sides are continuous in
`λ`, so the factorization extends across `Z` to every point of `U` (pp. 312–313), and with
`|ζ| ≤ 1` it bounds `Y_s` on `{χ_λ ; λ ∈ U} × ]0, ε₀[`, which gives the bound of (8). The
statement asks for the factorization only almost everywhere. (The exponent `1/2 + 2ε` printed
in the definition of `Y_s(v, v̌, χ, ε)` on p. 311 is read as `1/2 + ε`, as explained in
`RationalSemistandardWavePacketWeakRegularization.md`.) In clause 5, at a point off `Z` and
off those hyperplanes, `Y(ω, ε) → Σ_k y_k(ω, 0)` by clauses 3 and 4 and the continuity of the
`y_k`, and `Y(ω, ε) → L(ω)` by (10) summed over `s` with (6), so the two agree.

Waldspurger's argument uses Proposition V.1.1 and Corollary V.2.3 for the semistandard
parabolics `P` and `P̄'` (the expansion (6) of the weak constant term over `W(G|M)`),
Proposition IV.2.1 (the integral formula (9) for `J_{P'|P̄'}` twisted by `δ^ε_{P̄'}`), the
meromorphy and pole orders of the operators `J` near a point of the orbit, IV.3 (4), the
formula `μ = γ(G|M)² c(G|M)² j⁻¹` for the Plancherel density in the normalization of
`sourceWeylScale`, and the formula of V.3 for `°c_{P'|P}(s, ω)`, which is
`constantTermWeylOrbit` through `fiberComparison`.

## Source

[J.-L. Waldspurger, La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra, J. Inst. Math. Jussieu 2 (2003), 235–333](https://doi.org/10.1017/S1474748003000082),
source ID `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`; PDF page =
printed page − 234. The proof of Proposition VI.4.1(ii), printed pp. 310–313 (PDF
pp. 76–79): (6) on p. 310, assertion (8) on p. 311, (9), the functions `ζ` and `y` and the
factorization `Y = ζ y` on p. 312, the bound of `ζ`, (10) and the identification of the limit
on p. 313. Proposition V.1.1 is on p. 289, Corollary V.2.3 on p. 294 and the formula for
`°c` in V.3 on p. 295.
