# Lapid's formula (11) for Levi subgroups from its linear half and the projection property

Module `Langlands.Global.AdelicRelativeTruncatedInnerProductPolyExpReduction`, namespace
`Langlands.Global`. It proves one theorem, `relativeTruncatedInnerProductPolyExp_of_linearPairing`.
Imports:

- `Langlands.Global.AdelicRelativeTruncatedLinearPairingPolyExpStatement`, for
  `RelativeTruncatedLinearPairingPolyExpStatement` and, through its import, the target
  `RelativeTruncatedInnerProductPolyExpStatement`;
- `Langlands.Global.AdelicRelativeTruncationProjectionPairingStatement`, for
  `RelativeTruncationProjectionPairingStatement`.

## Sources

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
Math. Proc. 13 (2011), 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`, printed p.321 (PDF page 330):
formula (11), for which Lapid refers to Lapid–Rogawski, Proposition 8.4.1, and Lemma 5(1),
which he proves using the fact that `Λ^T` is a projection. The theorem uses the projection
property in the same way to pass from the linear pairing `(Λ^{T,Q} φ, ψ)` to the inner product
`(Λ^{T,Q} φ, Λ^{T,Q} ψ)` of (11), for the Levi subgroups `M_Q` and with the relative truncation
`Λ^{T,Q}`.

J. Arthur, *A trace formula for reductive groups II: applications of a truncation operator*,
Compositio Math. 40 (1980), 87–121, registered as
`arthur-1980-trace-formula-reductive-groups-II` (PDF page = printed page − 85): Lemma 1.3,
stated on p.91 and proved on p.92, `(Λ^T φ₁, φ₂) = (φ₁, Λ^T φ₂)` for `φ₁` slowly increasing
and `φ₂` rapidly decreasing, and the remark on p.92 that `Λ^T` extends to an orthogonal
projection on `L²(G(ℚ) \ G(𝔸)¹)`.

## The theorem

`relativeTruncatedInnerProductPolyExp_of_linearPairing` assumes

- `hproj : RelativeTruncationProjectionPairingStatement`: there is a threshold `c₁` such that
  for `T` with `c₁ < α(T)` for all simple relative roots `α`, both pairings below are integrable
  on `M_Q(F) \ M_Q(𝔸)¹` and
  `∫ Λ^{T,Q} φ(m g) · \overline{Λ^{T,Q} ψ(m g)} dm = ∫ Λ^{T,Q} φ(m g) · \overline{ψ(m g)} dm`;
- `hlin : RelativeTruncatedLinearPairingPolyExpStatement`: there is a threshold `c₂` such that
  for all `b`, `n` there is `l` with: under the exponent hypotheses of (11), there is
  `P ∈ PE_{≤ l}(A)` with `∫ Λ^{T,Q} φ(m g) · \overline{ψ(m g)} dm = P(T)` for `T` with
  `c₂ < α(T)` for all `α`;

and proves `RelativeTruncatedInnerProductPolyExpStatement`: formula (11) for the Levi subgroups,
with the threshold `max c₁ c₂`, the budget `l` and the function `P` of `hlin`.

## Proof

The two statements quantify over the same data `F`, `G`, `i`, `ν`, `hG`, `hi`, `hν`, `D`, `hρ`,
`K` with its four conditions, `rho`, `hsmooth` and the closedness of `rho`; the proof introduces
these, applies both hypotheses to them and takes `c₀ = max c₁ c₂`. For given `b`, `n` it takes
the `l` of `hlin`, and for given `Q`, `μ_M`, forms `φ`, `ψ`, exponent data and `g` the function
`P` of `hlin`, with its membership in `PE_{≤ l}(A)`. For `T` with `max c₁ c₂ < α(T)` for every
simple relative root `α`, both `c₁ < α(T)` and `c₂ < α(T)` hold; the identity of `hproj`
rewrites the integral of (11) as the linear pairing, and `hlin` evaluates the latter as `P(T)`.

Two Lean details: the statements are unfolded with `intro` followed by `dsimp only`, which
removes their `let` bindings (the family `𝓕`, `K_∞`, the quotient measure and the exponent set);
and the identity of `hproj`, whose integrand contains the `β`-redex left by the binding of the
point `m g`, is `β`-reduced and used by `rw`. A direct `Eq.trans` of the two integral identities
makes the elaborator compare the integrals, elaborated in two different modules, up to
definitional unfolding, which exceeds the default heartbeat limit; the rewrite matches them
syntactically.

## Scope

The module assumes both statements and proves neither.
