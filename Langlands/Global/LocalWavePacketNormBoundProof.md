# The bound (19) of Lapid's Lemma 10 for smooth wave packets

Module `Langlands.Global.LocalWavePacketNormBoundProof` proves
`Langlands.Global.LocalWavePacketNormBoundStatement` (module
`Langlands.Global.AdelicLocalWavePacketStatement`) as the theorem
`Langlands.Global.localWavePacketNormBound`.

## Statement

The statement is the bound (19) of Lapid's Lemma 10 for wave packets in Lapid's space `W_P`.
Take a number field `F`, a connected reductive group `G` over `F`, a parabolic subgroup
`P = MU` with a root presentation and a Levi projection `π : P → M` (`l ≫ π = 𝟙 M`), a maximal
compact subgroup `K` with `P(𝔸)K = G(𝔸)`, an Iwasawa-compatible Haar measure `μM` on `M(𝔸)`,
coordinates `e : ℝⁿ ≃ X^*(P) ⊗ ℝ` and a continuous compactly supported weight `β` with
`∫ β = 1`. Let `v j` be finitely many elements of `A^2_P`, and let `c j` be smooth functions on
`ℝⁿ` that vanish outside a compact set `S`. Let `E j` be continuations of the Eisenstein series
of `v j`, meromorphic in coordinates on a domain `D` that contains `{i e(x) | x ∈ S}`. Put

`Θ(g) = ∫ ∑_j c j x · E j (i e(x)) g d(spectralMeasure n)(x)`, `φ(x) = ∑_j c j x · v j`,

and let `μG` be the quotient of Haar measure on `G(𝔸)` by counting measure on `G(F)`. Then
`Ω(P, P) = weylParameterSet p l p l π` is finite, `Θ` is square integrable on
`G(F) \ G(𝔸)`, and

`∫ ‖Θ‖² dμG ≤ |Ω(P, P)| · ∫ Re (φ(x), φ(x))_P d(spectralMeasure n)(x)`,

where `(·,·)_P = inducedInnerProduct K hK.isCompact p l μM e β`.

## Proof

The Lean proof is one application of the reduction
`Langlands.Global.localWavePacketNormBoundReduction` (module
`Langlands.Global.LocalWavePacketNormBoundReduction`). That theorem proves
`LocalWavePacketNormBoundReductionStatement`: four statements together imply
`LocalWavePacketNormBoundStatement`. Each premise is a Library theorem:

1. `LocalWavePacketInnerProductStatement`: Lapid's Proposition 2, formula (4), for smooth wave
   packets regular near their support. This is `localWavePacketInnerProduct` (module
   `Langlands.Global.AdelicLocalWavePacketProof`).
2. `IntertwiningSquareIntegrableExpansionStatement`: `M(w, λ)φ` is a finite combination of
   vectors in `A^2_Q` with meromorphic coefficients whose domain contains the imaginary axis
   (Lapid, §2, p.312, Working hypothesis). This is
   `Langlands.Global.intertwiningSquareIntegrableExpansion` (module
   `Langlands.Global.LocalWavePacketMainTermLimitProof`).
3. `IntertwiningImaginaryUnitarityStatement`: `M(w, λ)` is unitary for imaginary `λ`, in the
   form of a Gram identity (Lapid, §2, p.312). This is
   `Langlands.Global.intertwiningImaginaryUnitarity` (module
   `Langlands.Global.LocalWavePacketMainTermLimitProof`).
4. `InducedInnerProductGramStatement`: `(·,·)_P` is positive on finite families in `A^2_P`, in
   Gram form. This is `inducedInnerProductGram` (module
   `Langlands.Global.AdelicInducedInnerProductGramProof`).

The proof writes the names of premises 2 and 3 in full. The module
`Langlands.Global.LocalWavePacketMainTermFamilyProof` proves the same two statements under the
same short names in the namespace `Langlands.Global.MainTermFamily`, and the full names leave
no doubt which declarations are used.

The argument inside the reduction is the standard derivation of (19) from (4). Formula (4) with
`P' = P` and `φ' = φ` writes `‖Θ‖²` as a sum over `s ∈ Ω(P, P)` of
`∫ (M(s, λ)φ(λ), φ(sλ))_P dλ`. Each term is at most `∫ (φ(λ), φ(λ))_P dλ`. This follows from
the positivity of `(·,·)_P` (premise 4) in place of Cauchy–Schwarz, the expansions of premise 2,
the unitarity of `M(s, λ)` (premise 3), and the invariance of the spectral measure under
`λ ↦ sλ`. The Markdown of `Langlands.Global.LocalWavePacketNormBoundReduction` describes these
steps in detail. The constant `|Ω(P, P)|` is the sharper form of Lapid's `|Ω|` explained in the
Markdown of `Langlands.Global.AdelicBoundedWavePacketStatement`.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in:
On Certain L-Functions, Clay Math. Proc. 13 (2011), pp. 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein` (volume PDF; PDF page = printed
page + 9): §2, p.312 (Working hypothesis and unitarity of `M(w, λ)` on the imaginary axis);
§3, p.314 (the space `W_P`, the norm (3) and Proposition 2 with formula (4)); §8, p.329
(Lemma 10 and the bound (19)). Lapid gives no details for (19) on `W_P`; the reduction
supplies them as described above.
