# Seminorm bound for the continued Jacquet integral of `GL_r(ℂ)`

The module `Langlands.Covering.KazhdanPatterson.KPComplexJacquetContinuationSeminormBoundStatement`
states that the analytic continuation of the Jacquet integral of `GL_r(ℂ)` is bounded, uniformly
for the parameter in a compact set, by finitely many derivative seminorms of the restriction to
`U(r)`. The statement is made for flat families whose members are `U(r)`-finite. It is the local,
quantitative form of the continuity of the Jacquet integral on the smooth principal series in its
compact picture, which H. Jacquet records in *Archimedean Rankin–Selberg integrals* (2009), §3.3
and §7.2, citing N. Wallach, *Real Reductive Groups II*, Theorem 15.4.1. The module states the
bound and does not prove it.

## Setting and conventions

The conventions are those of the module
`Langlands.Covering.KazhdanPatterson.KPComplexJacquetFunctionalEquationStatement`, which follows
Kazhdan and Patterson, *Metaplectic forms* (1984), §I.6, over `ℂ`. The definitions used are:

- `kpComplexCharacterFamily k s` is the family of characters
  `χᵢ(z) = (z/|z|)^{kᵢ} |z|_ℂ^{sᵢ}` of `ℂˣ`, with `|z|_ℂ = |z|²`. `principalSeries ℂ r χ` is the
  smooth principal series of `GL_r(ℂ)` induced from the upper triangular Borel subgroup.
- `IsKPComplexFlatFamily k F` says that `F s` lies in the principal series of
  `kpComplexCharacterFamily k s` for every `s ∈ ℂ^r` and that the restriction of `F s` to
  `U(r) = unitaryCompact ℂ r` does not depend on `s`.
- `kpComplexDominantRegion r` is the set of `s` with `Re(sᵢ - sⱼ) > 0` for all `i < j`.
- `kpComplexCoordinateJacquetIntegral f` is the Jacquet integral
  `∫_N ē(∑ᵢ n_{i,i+1}) f(w₀⁻¹ n) dn`. Here `N` is the upper triangular unipotent group in its
  entry coordinates `InversionRoot Fin.revPerm`, `w₀` is the permutation matrix of `Fin.revPerm`,
  `e = complexStandardCharacter` is `e(z) = exp(2πi(z + z̄))`, and `dn` is the product of the
  measures `|dz ∧ dz̄|` (twice Lebesgue measure) on the entries.
- `kFiniteFunctions V K` is the subspace of the functions in `V` whose right translates by `K`
  span a finite-dimensional space.
- `NormalizedIntertwining.Archimedean.iteratedRightDerivative ℂ D f` is the iterated right
  derivative `R(X₁) R(X₂) ⋯ R(X_m) f` along a word `D = [X₁, …, X_m]` of matrices. Each matrix is
  read as a real tangent direction at the identity of `GL_r(ℂ)`, and `(R(X) f)(g)` is the
  derivative at the identity of `h ↦ f(g h)` applied to `X`. The empty word gives `f`.

## The statement

`KPComplexJacquetContinuationSeminormBoundStatement` is the proposition: for every `r : ℕ`, every
`k : Fin r → ℤ` and every compact set `C ⊆ ℂ^r` there are

- a finite set `S` of words of `r × r` complex matrices, every letter `X` of which is
  skew-Hermitian (`Xᴴ = -X`), and
- a real constant `M`,

such that the following holds for every flat family `F` for `k` whose members `F s` are all
`U(r)`-finite (`F s ∈ kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily k s))
(unitaryCompact ℂ r)`). Let `c : ℂ^r → ℂ` be complex differentiable on all of `ℂ^r` with
`c s = kpComplexCoordinateJacquetIntegral (F s)` for every dominant `s`. Let `B` be a real number
with `‖R(D)(F 0)(κ)‖ ≤ B` for every word `D ∈ S` and every `κ ∈ U(r)`. Then `‖c s‖ ≤ M * B` for
every `s ∈ C`.

## Reading of the statement

- **Order of the quantifiers.** `S` and `M` depend only on `r`, `k` and `C`, not on the family
  `F`, the function `c` or the bound `B`. This uniformity in `F` is the content of the
  statement: for a single family, the function `c` is continuous and so bounded on `C`.
- **The seminorms.** A skew-Hermitian matrix `X` lies in the Lie algebra `𝔲(r)` of `U(r)`, and
  `exp(tX) ∈ U(r)`. So for `κ ∈ U(r)` the value `R(D)(F 0)(κ)` depends only on the restriction
  of `F 0` to `U(r)`, and it is the derivative `ρ(X₁) ⋯ ρ(X_m)` of that restriction under the
  right regular action of `U(r)`. By flatness the restriction is the same for every `F s`. The
  quantities `sup_{κ ∈ U(r)} ‖R(D)(F 0)(κ)‖` with `D ∈ S` are therefore finitely many continuous
  seminorms of the space of smooth functions on `U(r)`. Only derivatives along `𝔲(r)` occur,
  not along all of `𝔤𝔩_r(ℂ)`.
- **The function `c`.** The statement does not assert that `c` exists. It applies to any entire
  `c` that agrees with the Jacquet integral on the dominant region. The region is open and
  nonempty (it contains the `s` with `sᵢ = -i`) and `ℂ^r` is connected. So such a `c` is unique,
  and it is the analytic continuation of the Jacquet integral of the family.
- **The constant `B`.** The hypothesis on `B` holds for some `B` because `F 0` is smooth and
  `U(r)` is compact. If `S` is nonempty, every admissible `B` is nonnegative.
- **Rank zero.** For `r = 0` the group is trivial and the statement is a bound on the value of a
  function at the single point of `ℂ⁰`.

## Mathematical origin

**The source.** Jacquet, §3.3 (p. 17), works with `(π_{μ,u}, I_{μ,u})`. This is the representation
of `GL_n(F)` induced by the character `μ_u(a) = ∏ᵢ μᵢ(aᵢ) |aᵢ|_F^{uᵢ}` from the *lower* triangular
Borel subgroup. Its functions satisfy `f(v a k) = δ_n^{-1/2}(a) μ_u(a) f(k)` for `v` in the lower
triangular unipotent group, and they act by right shifts. Restricting to `K_n` identifies every
`I_{μ,u}` with one space `I_μ` of functions on `K_n`. The topology of `I_μ` is given by the
seminorms `sup_{k ∈ K_n} |ρ(X) f(k)|` with `X ∈ U(𝔨)`, and Jacquet stresses that only
derivatives along `U(𝔨)` occur. He then states that the ψ-form `λ_u` on `I_{μ,u}`, unique up to a
scalar, can be chosen so that `(u, f) ↦ λ_u(f)` is continuous on `ℂ^n × I_μ` and holomorphic in
`u` for each `f`. He cites Wallach, Theorem 15.4.1. In §7.2 (p. 47), for `Re u₁ < Re u₂ < ⋯ <
Re u_n` (his (7.3)), Jacquet defines `λ_u` by the convergent integral

`λ_u(f) = ∫_{N_n} f(v) · conj(θ_{ψ,n}(v)) dv`,

with `θ_{ψ,n}(v) = ψ(∑ᵢ v_{i,i+1})` (his (2.2), p. 3). Citing the same theorem, he states that
this form extends by analytic continuation to a linear form `λ_u` on `I_{μ,u}`, defined for all
`u` and never `0`.

**Joint continuity of the continued Jacquet integral.** The two citations give joint continuity
for the particular normalization of §7.2. Let `λ'` be a normalization as in §3.3, and fix `u₀`.
Choose `f₀ ∈ I_μ` with `λ'_{u₀}(f₀) ≠ 0`. Then `λ'_u(f₀) ≠ 0` for `u` near `u₀`. The continued
form `λ_u` is again a ψ-form, by analytic continuation of the identity
`λ_u(π_u(n) f) = θ_{ψ,n}(n) λ_u(f)`. By uniqueness of the ψ-form,
`λ_u = (λ_u(f₀) / λ'_u(f₀)) · λ'_u` near `u₀`, and the ratio is continuous in `u`
because `u ↦ λ_u(f₀)` is holomorphic. So `(u, f) ↦ λ_u(f)` is continuous near `{u₀} × I_μ`.

**From continuity to the bound.** Continuity at `(u₀, 0)` gives a neighbourhood `U` of `u₀`, finitely
many `X_j ∈ U(𝔨)` and `δ > 0` such that `|λ_u(f)| < 1` whenever `u ∈ U` and every
`sup_K |ρ(X_j) f| < δ`. By linearity in `f`, `|λ_u(f)| ≤ δ⁻¹ max_j sup_K |ρ(X_j) f|` for
`u ∈ U`. Finitely many such `U` cover a compact set of parameters. Each `X_j` is a finite complex
linear combination of words in a basis of `𝔨 = 𝔲(n)`, so each seminorm `sup_K |ρ(X_j) f|` is
bounded by a constant times the largest `sup_K |ρ(D) f|` over finitely many words `D` of
skew-Hermitian matrices. This gives the shape of the statement.

**Transfer to the conventions of the statement.** Let `F` be a flat family as in the statement,
and put `f'_s(g) = F s (w₀⁻¹ g)`.

- *Induction data.* Conjugation by `w₀` exchanges the upper and the lower triangular Borel
  subgroups and reverses the diagonal. The modulus character of the upper Borel subgroup becomes
  its inverse, so the half-modulus factor becomes Jacquet's `δ_n^{-1/2}`. Hence
  `f'_s ∈ I_{μ,u}` with `uᵢ = s_{r+1-i}` and `μᵢ(z) = (z/|z|)^{k_{r+1-i}}`. Over `ℂ` both
  sources use `|z|_ℂ = |z|²`.
- *The region.* Under this reversal the dominant region `Re sᵢ > Re sⱼ` (`i < j`) is exactly
  Jacquet's region (7.3).
- *The character.* Take `ψ = e`. Then `conj(θ_{ψ,n}(n)) = ē(∑ᵢ n_{i,i+1})`, which is the
  character factor of `kpComplexCoordinateJacquetIntegral`.
- *The measure.* The product of the measures `|dz ∧ dz̄|` and Jacquet's Haar measure on `N_n`
  differ by a positive constant factor.

Hence on the dominant region `kpComplexCoordinateJacquetIntegral (F s)` is a fixed positive
multiple of `λ_u(f'_s)`. Since `w₀ ∈ U(r)`, the restriction of `f'_s` to `U(r)` is the left
translate by `w₀⁻¹` of the restriction of `F 0`. It is therefore one element of `I_μ` for all
`s`, and its derivative seminorms equal those of `F 0`, because right derivatives commute with
left translations. By the identity theorem, an entire `c` as in the statement is the same
multiple of `s ↦ λ_{u(s)}(f'_0)`. The bound of the previous paragraph, applied to the compact
image of `C` under `s ↦ u(s)`, gives `S` and `M`.

**Scope.** The statement assumes the members of `F` are `U(r)`-finite. Jacquet's continuity holds
on all of `I_μ`, so the restriction only weakens the statement. It is the case needed to pass
from the continuation of the Jacquet integral on `U(r)`-finite families to arbitrary smooth flat
families by approximation. That passage is the entire continuation asserted by
`Langlands.KazhdanPatterson.KPComplexJacquetEntireContinuationStatement`.

## Sources and provenance

- H. Jacquet, *Archimedean Rankin–Selberg integrals*, in *Automorphic forms and L-functions II:
  Local aspects*, Contemp. Math. 489 (2009), author-posted version (page numbers are those of that
  version, where the PDF page equals the printed page):
  - (2.2), p. 3: the character `θ_{ψ,n}`;
  - §3.3, p. 17: the spaces `I_{μ,u}` and `I_μ`, the topology of `I_μ` given by the seminorms
    along `U(𝔨)`, and the joint continuity and holomorphy of `λ_u`;
  - §7.2, p. 47: the integral `λ_u(f) = ∫_{N_n} f(v) conj(θ_{ψ,n}(v)) dv` on (7.3) and its
    analytic continuation to all `u`.
- N. Wallach, *Real Reductive Groups II*, Academic Press (1992), Theorem 15.4.1. Jacquet cites it
  for both facts. This file follows Jacquet's account and was not checked against Wallach's text.
- D. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §I.6
  (printed pp. 101–105): the conventions of the imported module.
