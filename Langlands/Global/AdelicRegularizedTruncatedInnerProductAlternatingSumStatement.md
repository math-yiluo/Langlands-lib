# The inner product of truncated forms as an alternating sum of regularized integrals

Module `Langlands.Global.AdelicRegularizedTruncatedInnerProductAlternatingSumStatement`,
namespace `Langlands.Global`. It states one proposition,
`RegularizedTruncatedInnerProductAlternatingSumStatement`, and proves nothing. Imports:

- `Langlands.Global.AdelicRegularizedTruncatedInnerProduct`, for the values of the meromorphic
  continuation `HasRegularizedTruncatedInnerProduct` and the regularized value
  `regularizedTruncatedInnerProduct` (namespace `Langlands.Global.ArthurTruncation`);
- `Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement`, for the
  truncation `normOneTruncation` on `G(𝔸)¹`, the quotient measure on `G(F) \ G(𝔸)¹` and the four
  conditions on the maximal compact subgroup used there;
- `Langlands.Global.AdelicStandardParabolicFamilyConstruction`, for the standard parabolic family
  `StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν`, its automorphic forms
  `IsAutomorphicOn` and its constant terms `constantTerm`;
- `Langlands.Global.AdelicHarishChandraDecomposition`, for `StandardParabolicFamily.finsetIndex`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (printed page `n` is PDF page
  `n + 9`):
  - Lemma 5 (1), printed p.321: for `φ, ψ ∈ 𝒜_G`,
    `∑_{P ⊆ G} (−1)^{dim 𝔞_P^G} I_P(φ_P, ψ_P, τ̂_P, T, ω) =
    ∫_{G(F) \ G(𝔸)¹} Λ^T φ(g) \overline{Λ^T ψ(g)} dg`, "proved exactly as Lemma 4 using (8), (9)
    and the fact that `Λ^T` is a projection";
  - Lemma 4 and its proof, printed p.319: the analogue for one form, an equality of meromorphic
    functions, proved for `Re ω` sufficiently regular in the negative chamber by interchanging
    the sums and Langlands' combinatorial lemma (9), printed p.317,
    `∑_{P ⊇ R} (−1)^{dim 𝔞_P^G} τ_R^P τ̂_P = 1` if `R = G` and `0` otherwise;
  - §5.2, printed p.320, the definition of `I_P(φ, ψ, χ_C, T, ω)`;
  - §7, printed pp.323–324, where the first part of Lemma 5 is applied to Eisenstein series.
- H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic forms*, J. Amer. Math. Soc. 12
  (1999), 173–240, cited by Lapid in §5.2 for the regularized inner product.
- J. Arthur, *A trace formula for reductive groups II: applications of a truncation operator*,
  Compositio Math. 40 (1980), 87–121, registered as
  `arthur-1980-trace-formula-reductive-groups-II`: Lemma 1.3, printed pp.91–92 (`Λ^T` is
  self-adjoint on pairs of a slowly increasing and a rapidly decreasing function), and the
  remark after it, p.92 (`Λ^T` extends to an orthogonal projection on `L²`); Lemma 1.4,
  printed pp.95–96, the bound on Siegel sets that makes `Λ^T φ` rapidly decreasing.

Provenance: derived. Lemma 5 (1) is an equality of meromorphic functions of `ω`. For fixed
group and auxiliary data (torus, cocharacter, reflection and height data, the subgroup `K`, the
matrix embedding, the smooth structure and the Haar measure `μ₁`), the Lean statement uses one
threshold for `T`, uniform in the forms, `T` and `ω₀`. It evaluates the identity at every `ω₀`
where all the terms on the left have holomorphic values. Lapid likewise fixes these choices in
§2 (printed p.311) before his regularity convention for `T` (printed p.318).

## The statement

`RegularizedTruncatedInnerProductAlternatingSumStatement` quantifies over: a number field `F`;
a connected reductive `G` (`hG`); a maximal split torus `i` (`hi`) with generic cocharacter `ν`
(`hν`); reflection data `D`; the bijectivity `hρ` of the restriction of characters of the
minimal standard parabolic to the torus; a subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement` (maximal compact, Iwasawa for the
minimal standard parabolic, `hK₀`, Iwasawa for every standard parabolic, compatible with every
positive torus setup); a closed matrix embedding `rho : G → GL_N`; a smooth structure `hsmooth`
of relative dimension `d`; and a Haar measure `μ₁` on `G(𝔸)¹`. Write
`𝓕 = ofMaximalSplitTorus hG i hi ν hν`, `K_∞ = K ∩ G(F_∞)`, `μQ` for the quotient measure of
`μ₁` on `G(F) \ G(𝔸)¹`, `Λ^T = normOneTruncation hG hi D hK₀ hρ T`, and for `SP ⊆ Δ_0`
(`P = 𝓕.finsetIndex SP`) `φ_P = 𝓕.constantTerm P φ` and
`I_P(φ_P, ψ_P, ω) = regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SP T φ_P ψ_P ω`.

The conclusion: there is a real `c₀` such that for all automorphic forms `φ`, `ψ` on
`G(F) \ G(𝔸)` (`𝓕.IsAutomorphicOn hsmooth K_∞ rho 𝓕.top`), every `T ∈ V T` with `c₀ < α(T)` for
every simple relative root `α`, and every `ω₀ ∈ 𝔞_{0,ℂ}^* = (V T →ₗ[ℝ] ℂ)` such that for every
`SP ⊆ Δ_0` some `v` satisfies `HasRegularizedTruncatedInnerProduct … SP T φ_P ψ_P ω₀ v`,

`∑_{SP ⊆ Δ_0} (−1)^{|Δ_0| − |SP|} I_P(φ_P, ψ_P, ω₀) =
∫_{G(F) \ G(𝔸)¹} Λ^T φ(q) · \overline{Λ^T ψ(q)} dμQ(q)`.

Here `Δ_0 = simpleFinset ν hG hi`. The threshold `c₀` depends only on the data before it, not on
the forms, `T` or `ω₀`.

## Correspondence with the source

- *Signs.* `dim 𝔞_P^G = |Δ_0| − |Δ_0^P|`.
- *The cone.* Lemma 5 (1) uses the cone `χ_C = τ̂_P`, the cone fixed in
  `Langlands.Global.AdelicRegularizedTruncatedInnerProduct`: on `𝔞_P^G`, `τ̂_P` is the
  characteristic function of the open simplicial cone spanned by the coroots `α^∨`, `α ∈ Δ_P`.
  The `Q`-terms of `twistedTruncatedInnerProduct` are Lapid's `Q`-terms
  `∫_{Q(F) \ G(𝔸)¹} Λ^{T,Q}φ_P \overline{Λ^{T,Q}ψ_P} e^{⟨ω, H_Q⟩} τ_Q^P(H_Q − T) τ̂_P(H_P − T)`.
  The products of the two relative truncations agree with Lapid's. Each of the Library's
  relative truncations differs from the display on Lapid's printed p.312 by the real sign
  `(−1)^{dim 𝔞_Q^G}`, which cancels in the product; see the page of the definitions module. For
  `Q = G` the sign is `1`, and both conventions give Arthur's truncation `Λ^T`.
- *Meromorphic identity and well-definedness.* Lapid's statement is an identity of meromorphic
  functions. The regularized value `regularizedTruncatedInnerProduct` is a chosen value of the
  continuation; it is well defined because the continuation is unique: the integrals converge
  absolutely on a tube over a convex set of real parts, whose interior is connected; a
  meromorphic function that agrees with the integrals on a nonempty open subset of it agrees with
  them on its whole holomorphy domain there, so two such functions agree at every point where
  both are holomorphic (this is the clause (value) of
  `RegularizedTruncatedInnerProductBasicStatement`). So at a point where all the continuations
  are holomorphic, their values are the regularized values, and the identity of meromorphic
  functions gives the identity of the values.
- *Threshold.* Lapid's `T` is sufficiently regular in the positive Weyl chamber of `𝔞_0^G`
  (printed p.318). Here this is `c₀ < α(T)` for every simple relative root `α`. The threshold
  `c₀` is chosen after the group and auxiliary data, so it may depend on them, and it is uniform
  in the forms, `T` and `ω₀`, as required when the lemma is applied to families of forms.
- *Constant terms.* For `SP = Δ_0`, `𝓕.constantTerm 𝓕.top φ = φ` (`constantTerm_top`). The
  family's constant term `𝓕.constantTerm` and the constant term `ArthurTruncation.constantTerm`
  inside `relativeTruncation` are integrals over the same unipotent radical, since
  `Standard.unipotentToParabolic i ν J ≫ Standard.parabolicHom i ν J = Standard.unipotentHom i ν J`
  (`Standard.unipotentToParabolic_comp`).
- *The term `Q = G`.* On `G(𝔸)¹` the height lies in `𝔞_0^G`
  (`ArthurTruncation.height_mem_realCorootSpan_of_normOne`), so `H_G = 0` there and the twist
  `e^{⟨ω, H_G⟩}` of the `Q = G` term is `1`; for `SP = Δ_0` the relative truncation is Arthur's
  truncation `Λ^T`.

## Why it is true

The following outline explains the statement; it is not proved here.

1. *Common region of convergence.* When `Re ω` is sufficiently regular in the negative chamber,
   all the integrals defining `I_P(φ_P, ψ_P, τ̂_P, T, ω)`, for all `P`, converge absolutely, and
   there the regularized values are the integrals.
2. *Relative truncations of constant terms.* For `R ⊆ P`, `Λ^{T,R}(φ_P) = Λ^{T,R}φ`, since the
   constant terms of `φ_P` along the parabolics `R' ⊆ R` are those of `φ` (transitivity of
   constant terms).
3. *Interchange and Langlands' lemma.* In that region the left-hand side is
   `∑_R ∫_{R(F) \ G(𝔸)¹} Λ^{T,R}φ \overline{Λ^{T,R}ψ} e^{⟨ω, H_R⟩}
   ∑_{P ⊇ R} (−1)^{dim 𝔞_P^G} τ_R^P(H − T) τ̂_P(H − T)`, and by (9) only `R = G` remains:
   `∫_{G(F) \ G(𝔸)¹} Λ^T φ \overline{Λ^T ψ}`, which does not depend on `ω`.
4. *Continuation.* The left-hand side is a sum of meromorphic functions of `ω` on the connected
   space `𝔞_{0,ℂ}^*`, constant on a nonempty open set, hence constant where it is holomorphic;
   at the points where every term is holomorphic it is the sum of the values.

For `T` beyond the threshold `c₀`, `Λ^T φ` and `Λ^T ψ` are rapidly decreasing on Siegel sets
(Arthur 1980, Lemma 1.4), so that the right-hand side is an absolutely convergent integral, and
`Λ^T` is self-adjoint and extends to an orthogonal projection on `L²(G(F) \ G(𝔸)¹)` (Arthur
1980, Lemma 1.3 and the remark after it), the fact quoted by Lapid.

## Use

In the proof of his Proposition 1 (§7), Lapid applies Lemma 5 (1) to two Eisenstein series and
splits the regularized integrals of their constant terms, by sesquilinearity, into a part whose
value at `ω = 0` is the main term of the asymptotic formula and a part that is polynomial
exponential in `T` by the second part of Lemma 5; his Lemma 1 then passes to the limit
`ω → 0`.

## Scope

The statement concerns the cone `χ_C = τ̂_P`, the canonical family `ofMaximalSplitTorus` and the
points `ω` where all regularized integrals are defined. Nothing is proved here.
