# Regular intertwining preserves square-integrable induced forms

`intertwiningRegularSquareIntegrable` proves
`IntertwiningRegularSquareIntegrableStatement`. For the parabolic data of
the statement and a source form `φ` in `A²_P`, it gives a real threshold
such that, for every parameter `λ` in the corresponding regular region,
the intertwining operator

`M(w, λ)φ(g) = m_Q(g)^{-wλ} ∫ φ_λ(w⁻¹ v g) dv`

lies in `A²_Q`. This is `IsIwasawaCompact.intertwiningOperator`: the
intertwining integral `IsIwasawaCompact.intertwiningIntegral` over
`(V(F) ∩ wU(𝔸)w⁻¹) \ V(𝔸)` multiplied by the inverse target height
power `m_Q(g)^{-wλ}`. The integral itself equals `m_Q^{wλ}` times the
operator output, and in general it does not satisfy the split-component
equivariance required for `A²_Q`.

## Scope

The theorem applies to two parabolic subgroups `P = M ⋉ U` and
`Q = M' ⋉ V` of a connected reductive group `G` over a number field,
each with a parabolic root presentation, and to a rational point `w`
with an isomorphism `c : M' → M` satisfying `IsWeylConjugation`
(`l(c(m')) = w⁻¹ l'(m') w`). The parabolics need not be standard. One
maximal compact subgroup `K` of `G(𝔸)` gives Iwasawa decompositions for
both `P` and `Q`. The source form is any `φ` satisfying
`IsSquareIntegrableInducedForm` for `P`; it need not lie in the isotypic
part of a single irreducible automorphic representation of `M`.

## Proof

The proof first supplies the two analytic inputs to
`intertwiningUniformAutomorphy_of_analytic`. The theorem
`intertwiningSmoothSlices` gives plot-smooth infinite slices. It uses the
uniform derivative growth exponent of the source form to choose one
regularity threshold for all differentiation orders. Near an infinite
point, the derivative bounds for a fixed regular parameter share an
integrable factor, with constants depending on the derivative list.
For center finiteness, `leviRestrictionCenterTransfer` supplies one
operator on the normalized Levi restrictions for both parabolics.
`intertwiningStabilizerModulus` supplies the quotient Haar factor.
`intertwiningUniformCenterIdealReduction` uses these identities,
integration by parts against compact smooth functions on the target
Levi, and Fubini's theorem to show that the source's cofinite center
ideal annihilates the regular output slices. The automorphy reduction
combines smoothness and center finiteness with left invariance,
continuity, finite level, compact finiteness, and moderate growth.

`intertwiningRegularSquareIntegrable_of_automorphy` takes the maximum of
the automorphy and scalar-kernel integrability thresholds. The normalized
Levi formula gives split-component equivariance of the operator. For the
square norm, the same formula expresses the normalized operator output on
`K × [M']` as an integral of translated normalized source values weighted
by the scalar Iwasawa kernel. At each fixed radical variable, a source
Iwasawa decomposition gives a right translation on the Levi quotient and a
left translation on the compact factor. The quotient measure transport
along the Levi isomorphism contributes one positive scalar. Weighted
Cauchy–Schwarz and Tonelli then bound the output squared norm using the
integrable kernel and the source squared norm on `K × [M]`. These are the
quotient measures and compact Haar probabilities of
`IsSquareIntegrableInducedForm`.

## Sources

The spaces `A²_P` and the integral `∫ φ_λ(w⁻¹ v g) dv` are those of
Lapid, *On Arthur's asymptotic inner product formula of truncated
Eisenstein series*, Clay Math. Proc. 13 (2011), §2, pp. 311–312. The
operator is that of Bernstein–Lapid, *On the meromorphic continuation of
Eisenstein series*, J. Amer. Math. Soc. 37 (2024), §2.2, p. 191, where
`[M(w, λ)φ]_{wλ}` is the integral, so that `M(w, λ)φ` carries the inverse
target height factor `m_Q^{-wλ}`. The normalized Levi formula with this
factor is their (6.5), p. 201. The corresponding classical result is
Mœglin–Waldspurger, *Spectral decomposition and Eisenstein series*,
II.1.6 (i), pp. 87–88. There the parabolics are standard and the source
form lies in the `π`-isotypic part of the automorphic forms on
`U(𝔸)M(F) \ G(𝔸)`, for an irreducible automorphic representation `π` of
`M` that already includes the parameter twist. The integral then
converges when `Re π` is regular and is an automorphic form of type `wπ`.
