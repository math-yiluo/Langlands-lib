# The functional equation of the Jacquet integral over the complex numbers

The module `Langlands.Covering.KazhdanPatterson.KPComplexJacquetFunctionalEquationStatement`
states Theorem I.6.6 of Kazhdan and Patterson (§I.6, p. 105): the Jacquet integral `λ = λ_I`,
continued meromorphically, transforms under the intertwining integrals `I_w` by an explicit
product of local factors,

`⟨λ, I_w f⟩ = ∏_{α > 0, wα < 0} ω(η_α) ε(ω_α)⁻¹ L(ω_α) L(|·| ω_α⁻¹)⁻¹ · ⟨λ, f⟩`  for `f ∈ V(ω')`.

It also states the convergence assertions that the theorem uses: the convergence part of
Proposition I.6.1 (p. 102) for `I_w`, and the convergence of the Jacquet integral at the dominant
parameters. Over `F = ℂ` the cover splits, `G̃ ≅ GL_r(ℂ) × μ_n(ℂ)` (p. 101), so the genuine
principal series `V(ω')` are the principal series of `GL_r(ℂ)` tensored with the fixed faithful
character of `μ_n`, and the statement is made for `GL_r(ℂ)` itself. The source presents the
theorem as a special case of the functional equation of Jacquet (its reference [22]) and does not
prove it. The module does not prove the statement.

## Setting

- **Characters.** Every continuous character of `ℂˣ` has the form `z ↦ (z/|z|)^k |z|_ℂ^s` with
  `k ∈ ℤ`, `s ∈ ℂ` and `|z|_ℂ = z z̄ = |z|²`. This is `kpComplexCharacter k s`. A character of the
  diagonal torus is a family `χᵢ = kpComplexCharacter (k i) (s i)`, `i < r`, with `k ∈ ℤ^r` and
  `s ∈ ℂ^r`; `kpComplexCharacterFamily k s` indexes it by `ℕ`, as `principalSeries` requires.
- **Principal series.** `principalSeries ℂ r (kpComplexCharacterFamily k s)` is the space of smooth
  functions `f` on `GL_r(ℂ)` with `f(diag(a) u g) = ∏ᵢ χᵢ(aᵢ) |aᵢ|_ℂ^{(r-1)/2 - i} f(g)` for upper
  unipotent `u` (positions `i = 0, …, r-1`): the normalized induction from the upper triangular
  Borel subgroup, the space `V(ω')` of p. 101.
- **Flat families.** `IsKPComplexFlatFamily k F` says that `F s` lies in the principal series of
  `(k, s)` for every `s ∈ ℂ^r` and that the restriction of `F s` to `U(r)` (`unitaryCompact ℂ r`)
  does not depend on `s`. These are the sections `t ↦ f_t` of the source, with the parameter `s`
  in place of its twist `t`. By the Iwasawa decomposition, every smooth function on `U(r)` that
  transforms on the left under the diagonal torus of `U(r)` by `(z/|z|)^{kᵢ}` in each entry is the
  restriction of exactly one member of each principal series of `(k, s)`.
- **Measures.** On each matrix entry the source uses `|dz ∧ dz̄|` (Remark after Lemma I.6.2,
  p. 102), which is twice Lebesgue measure. `kpComplexCoordinateMeasure ι` is
  `2^{card ι} • Measure.pi (fun _ => volume)` on `ι → ℂ`.
- **Additive character.** `complexStandardCharacter` is the pullback of `x ↦ exp(2πix)` along the
  trace `ℂ → ℝ`, so it is `e(z) = exp(2πi(z + z̄))`, the character fixed on p. 105.
- **Permutations.** `GeneralLinear.permutation r ℂ σ` is the permutation matrix `w` with
  `w e_j = e_{σ j}`. Then `w⁻¹ diag(t) w = diag(t_{σ j})_j`, so `(wω)(t) = ω(w⁻¹ t w)` is the
  character with parameters `(k ∘ σ⁻¹, s ∘ σ⁻¹)`. For the positive root `α = (i, j)`, `i < j`,
  with coroot `α^∨(x) = diag(…, x, …, x⁻¹, …)` (`x` at `i`, `x⁻¹` at `j`), `wα = (σ i, σ j)`, so
  `wα < 0` means `σ j < σ i`.

## The definitions

- `GeneralLinear.InversionRoot σ` is the finite type of positions `(i, j)` with `i < j` and
  `σ⁻¹ j < σ⁻¹ i`. These are the positions of `N*(w) = N ∩ w N̄ w⁻¹`: conjugation by `w⁻¹` sends
  the elementary matrix at `(i, j)` to the one at `(σ⁻¹ i, σ⁻¹ j)`, which is below the diagonal
  exactly for these positions. The inverse of `GeneralLinear.inversionCoordinates σ` gives the
  unique element of `N*(w)` with coordinates `x`. The chart's entry formula gives diagonal
  entries `1` and fills every remaining off-diagonal entry with `0`.
- `kpComplexCoordinateMeasure` takes the product of `complexStandardMeasure.measure` over the
  coordinates, giving a factor of twice Euclidean area at each entry.
- `kpComplexIntertwiningIntegral σ f g` is `∫ f(w⁻¹ n(x) g) dx` over these coordinates with
  `kpComplexCoordinateMeasure`: the integral `(I_w f)(g) = ∫_{N*(w)} f(w⁻¹ n g) dn` of p. 101.
- `kpComplexIntertwiningRegion σ` is the set of `s` with `Re(sᵢ - sⱼ) > 0` whenever `i < j` and
  `σ j < σ i`, that is, for the positive roots `α` with `wα < 0`: the region of Proposition I.6.1.
  For a coordinate `(a, b)` of `N*(w)`, the root that controls convergence is `(σ⁻¹ b, σ⁻¹ a)`,
  and with `i = σ⁻¹ b`, `j = σ⁻¹ a` the two descriptions agree.
- `kpComplexDominantRegion r` is the set of `s` with `Re(sᵢ - sⱼ) > 0` for all `i < j`.
- `kpComplexCoordinateJacquetIntegrand f x` is `ē(∑ᵢ x_{i,i+1}) f(w₀⁻¹ n(x))` with `w₀` the
  permutation matrix of `Fin.revPerm`, for which `N*(w₀) = N`; `kpComplexCoordinateJacquetIntegral f`
  is its integral for `kpComplexCoordinateMeasure`. This is `⟨λ_I, f⟩` (pp. 104–105, `λ_η` with
  `η` the identity). The factor in the functional equation depends on the specified character
  and measure.
- `IsKPComplexJacquetContinuation k Λ` says that `Λ s` is a linear form on all functions on
  `GL_r(ℂ)` for every `s`, and that for every flat family `F` for `k` there is a set `U` such that
  `s ↦ Λ s (F s)` is meromorphic on `ℂ^r` with domain of holomorphy `U`, in the sense of
  `Langlands.Analysis.Meromorphic.IsMeromorphicOn`, and equals the Jacquet integral of `F s` at
  the dominant points of `U`. In `IsMeromorphicOn`, `U` is open and dense, and
  `f(s) = Λ s (F s)` is holomorphic on `U`. Every ambient point has an open connected
  neighborhood `V` with holomorphic `g` and `h` on `V`, with `g` nonzero somewhere on `V`
  and `g(s) f(s) = h(s)` for `s ∈ U ∩ V`. This gives local meromorphic extensions across
  the complement of `U`. Only the values of `Λ s` on the principal series of `(k, s)`
  enter the statement.
- `kpComplexLFactor d a` is the L-factor of p. 101 for `χ = (z/|z|)^d |z|_ℂ^a`. The source writes
  `χ(z) = z^{-m} |z|_ℂ^t` or `z̄^{-m} |z|_ℂ^t` with `m ≥ 0` and sets `L(χ) = (2π)^{1-t} Γ(t)`. Since
  `(z/|z|)^d = z^d |z|_ℂ^{-d/2} = z̄^{-d} |z|_ℂ^{d/2}`, one has `m = |d|` and `t = a + |d|/2`.
- `kpComplexEpsilonFactor d` is `ε(χ) = i^{-m}`, `m = |d|` (p. 105), given by the inverse of
  `complexTateEpsilon d.natAbs`.
- `kpComplexJacquetFactor σ k s` is the product over `i < j` with `σ j < σ i` of
  `(-1)^{kᵢ} · ε(kᵢ - kⱼ)⁻¹ · L(kᵢ - kⱼ, sᵢ - sⱼ) / L(kⱼ - kᵢ, 1 - (sᵢ - sⱼ))`. For `α = (i, j)`:
  `ω_α(x) = ω(α^∨(x)) = χᵢ(x)/χⱼ(x)` is the character with parameters `(kᵢ - kⱼ, sᵢ - sⱼ)`;
  `η_α = diag(1, …, -1, …, 1)` with `-1` at position `i` (p. 105), so `ω(η_α) = χᵢ(-1) = (-1)^{kᵢ}`;
  and `|·|_ℂ ω_α⁻¹` has parameters `(kⱼ - kᵢ, 1 - (sᵢ - sⱼ))`.

## The statement

`KPComplexJacquetFunctionalEquationStatement` asserts, for every `r` and every `k ∈ ℤ^r`:

1. for every flat family `F` for `k` and every dominant `s`, the Jacquet integrand of `F s` is
   integrable;
2. there is a continuation `Λ` with `IsKPComplexJacquetContinuation k Λ`;
3. for every permutation `σ`, every flat family `F` and every `s` in
   `kpComplexIntertwiningRegion σ`, the integrand of `I_w (F s)` at `g` is integrable for every
   `g`, and `I_w (F s)` lies in the principal series of `(k ∘ σ⁻¹, s ∘ σ⁻¹)`;
4. for every permutation `σ`, all continuations `Λ` for `k` and `Λ'` for `k ∘ σ⁻¹`, and every
   flat family `F` for `k` such that `F 0` is `U(r)`-finite (it lies in `kFiniteFunctions` of the
   principal series of `(k, 0)` for `unitaryCompact ℂ r`), there is a nonempty open set `W`
   contained in `kpComplexIntertwiningRegion σ` on which
   `Λ' (s ∘ σ⁻¹) (I_w (F s)) = kpComplexJacquetFactor σ k s · Λ s (F s)`.

## Reading of the statement

- **The continuation.** For `w ≠ 1` the parameters `s` and `s ∘ σ⁻¹` never lie in the dominant
  region together, so the sufficient convergence condition of the source, dominance, cannot hold
  for both sides of the functional equation at once. (Individual sections can have more
  convergence than dominance guarantees.) The source therefore uses the meromorphic continuation of
  `t ↦ ⟨λ, f_t⟩` ("hence `λ` can be defined on a generic `V(ω')`", p. 105). Part 2 asserts that
  such a continuation exists. Part 4 holds for every continuation, because the values of `Λ s`
  off the domains of holomorphy are not determined by the definition.
- **Why the identity is asserted on an open set.** Let `F` be a flat family with `F 0`
  `U(r)`-finite. The restrictions of the `F s` to `U(r)` are one function, which lies in a
  finite-dimensional space `E` stable under right translation by `U(r)`. Since `I_w` commutes with
  right translations, the `I_w (F s)` lie in the sum of the isotypic components, for the finitely
  many `U(r)`-types of `E`, of the principal series of `(k ∘ σ⁻¹, s ∘ σ⁻¹)`. Restricted to `U(r)`,
  this sum is a finite-dimensional space `E'` independent of `s`, since each `U(r)`-type occurs
  in a principal series with finite multiplicity. Choose flat families `F'_1, …, F'_d` for
  `k ∘ σ⁻¹` whose restrictions to `U(r)` form a basis of `E'`. Then
  `I_w (F s) = ∑ c_m(s) F'_m(s ∘ σ⁻¹)` with coefficients holomorphic on the region of convergence,
  and by linearity the left side of part 4 is `∑ c_m(s) Λ'(s ∘ σ⁻¹)(F'_m(s ∘ σ⁻¹))`. On the
  intersection of the region of convergence with the domain of holomorphy of `s ↦ Λ s (F s)` and
  with the preimages under `s ↦ s ∘ σ⁻¹` of the finitely many domains of holomorphy of the
  `s' ↦ Λ' s' (F'_m s')`, both sides are holomorphic: they represent meromorphic germs on the
  region. At regular points of these germs outside that common domain, the chosen values of `Λ`
  and `Λ'` can be exceptional, so the identity is a statement about the represented germs. The
  region `kpComplexIntertwiningRegion σ` is convex, hence connected, and the common domain is open
  and dense in it, so every nonempty open `W` in the region meets it in a nonempty open set. By the
  identity theorem, the existence of `W` as in part 4 is therefore equivalent to equality of the
  two meromorphic germs on the region. That is the
  source's identity for generic `ω` in the region. Conversely, that identity gives such a `W`: the
  common domain with the poles of `kpComplexJacquetFactor σ k s` removed.
- **`U(r)`-finite families.** The source states the identity for every `f ∈ V(ω')`.
  Part 4 assumes `U(r)`-finiteness, which supplies the fixed finite-dimensional space
  of compact restrictions used above. For an arbitrary smooth flat family, such a
  space would need a separate argument. The smooth extension would require control
  of the meromorphic pairing with the parameter-dependent intertwined section,
  for example through a continuity and holomorphy theorem for the continued
  Jacquet functional.
- **Convergence.** Part 3 is the convergence assertion of Proposition I.6.1 (p. 102): the
  integral defining `I_w` converges if `⟨α, σ(ω)⟩ > 0` for all `α > 0` with `wα < 0`, where
  `⟨α, σ(ω)⟩ = Re(sᵢ - sⱼ)` for `α = (i, j)`. It adds that `I_w (F s)` lies in the principal
  series of `wω`, which the source takes for granted when it defines `I_w : V(ω') → V(wω')`
  (p. 101). The analyticity in `t` and the holomorphic continuation of
  `∏_{α>0, wα<0} L(ω_α)⁻¹ I_w` asserted by Proposition I.6.1 are not stated. Part 1 is the
  convergence of the Jacquet integral at the dominant parameters (p. 104).
- **`I_w` and `I'_w`.** The sentence before the theorem speaks of `f ↦ ⟨λ, I'_w f⟩`, with the
  normalized operator `I'_w` of p. 103. The displayed identity of Theorem I.6.6 has the
  unnormalized `I_w` of p. 101, and the module states that identity. The check below confirms that
  the factor belongs to `I_w`.
- **A check of the constant.** For `r = 2`, `k = 0`, `a = s₀ - s₁` with `0 < Re a`, and `f°` the
  `U(2)`-invariant member with `f°(1) = 1`, one has `f°(w⁻¹ n(x)) = (1 + |x|²)^{-(a+1)}`, so
  `I_w f° = (2π/a) f°`. The Hankel transform `∫₀^∞ J₀(bρ) ρ (1+ρ²)^{-(a+1)} dρ = b^a K_a(b)/(2^a Γ(a+1))`
  gives `⟨λ, f°⟩ = 4π (2π)^a K_a(4π)/Γ(a+1)`, and the same formula with `-a` continues `λ` to the
  principal series of `(s₁, s₀)`. Since `K_{-a} = K_a`, both sides of the identity equal
  `(2π)^{1-a} · 4π K_a(4π)/(a Γ(1-a))`. This confirms the constant together with the normalizations
  of the measure and of `e`. It does not test the signs `(-1)^{kᵢ}` and `i^{|kᵢ-kⱼ|}`, which are
  taken from the source.
- **Comparison with Tate's factors.** `kpComplexLFactor d a` multiplies `Complex.Gammaℂ t` by `π`.
  At a regular point `Complex.Gammaℂ t` gives Tate's complex factor `2(2π)^{-t} Γ(t)` of (3.2.1),
  so `π` cancels in each
  L-factor ratio. The Library's `gammaComplex` gives the same Tate factor at regular points
  and records its poles through the entire reciprocal. Tate's (3.2.5) gives
  `ε(χ, ψ, dx) = i^m` for `ψ(z) = exp(2πi Tr_{ℂ/ℝ} z)`,
  which is `e`, and `dx = i dz ∧ dz̄`, which is `|dz ∧ dz̄|`. So the source's `ε(ω_α)⁻¹ = i^m` is
  Tate's `ε(ω_α, e, |dz ∧ dz̄|)`.

## Comparison with the sources

- Kazhdan–Patterson §I.6, pp. 101–105. The module states Theorem I.6.6 for the principal series
  of `GL_r(ℂ)`, for all `r` and all `ω`, with the `U(r)`-finiteness qualification above and the
  convergence assertions of Proposition I.6.1 and of the Jacquet integral.
- The source gives no proof of Theorem I.6.6. It calls the theorem a special case of the functional
  equation of its reference [22] (H. Jacquet, *Fonctions de Whittaker associées aux groupes de
  Chevalley*, Bull. Soc. Math. France 95 (1967), 243–309), see also [43] (F. Shahidi, *Functional
  equation satisfied by certain L-functions*, Compositio Math. 37 (1978), 171–207) and [44]
  (F. Shahidi, *Whittaker models for real groups*, Duke Math. J. 47 (1980), 99–125). The Remark
  after the theorem sketches a deduction from the global functional equation of Theorem II.1.3:
  up to a constant, which is then evaluated for `r = 2` with a special choice of `f`.

## The expected proof

1. Convergence (parts 1 and 3). By the Iwasawa decomposition,
   `|f(w⁻¹ n g)| ≤ sup_{U(r)} |f| · φ(w⁻¹ n g)`, where `φ` is the `U(r)`-invariant member of the
   principal series with real parameters `Re s`. The integral of `φ` over `N*(w)` factors along a
   reduced decomposition of `w` into rank-one integrals `∫_ℂ (1 + |x|²)^{-(1 + Re(sᵢ - sⱼ))} dx`
   over the inversions (Gindikin–Karpelevich). These converge exactly on the region, and `I_w f`
   inherits the left transformation law from that of `f` and the change of variables
   `n ↦ t n t⁻¹`. Smoothness in `g` follows by differentiating under the integral sign. The Jacquet
   integrand is bounded by the integrand of `I_{w₀}`.
2. Continuation (part 2). The analytic continuation of the Jacquet integral in `s` is due to
   Jacquet [22], and it is holomorphic. Part 2 asks for it on all smooth flat families, not only
   `U(r)`-finite ones, which also uses the continuity of the continued integral in `f`.
3. Functional equation (part 4). Factor `I_w = I_{s_{β_1}} ⋯ I_{s_{β_l}}` along a reduced
   decomposition (the analogue of Proposition I.2.3(a), p. 101). The factor is multiplicative over
   the inversions in the same way, so it suffices to treat a simple reflection `s_β`. Writing the
   Jacquet integral of `GL_r` as the Jacquet integral of the Levi subgroup of type
   `(1, …, 2, …, 1)` applied to an integral over its unipotent radical reduces the identity to
   `GL₂`. For `GL₂` it can be computed on the functions of each `U(2)`-type, as in the check above,
   or derived from the local functional equation of Tate for `ω_α`.

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed
  page − 33.
  - Printed p. 101 (PDF p. 68): `G̃ ≅ G × μ_n(F)` over `ℂ`, `|z|_ℂ = z z̄`, `V(ω')`, `I_w`, the
    L-factors, and the analogue of Proposition I.2.3(a).
  - Printed p. 102 (PDF p. 69): Proposition I.6.1, and the Remark after Lemma I.6.2 that the
    measure on `ℂ` is `|dz ∧ dz̄|`.
  - Printed p. 103 (PDF p. 70): `I'_w` and `ω_α(x) = ω(h_α(x))`.
  - Printed p. 104 (PDF p. 71): the integrals `λ_η` and their convergence.
  - Printed p. 105 (PDF p. 72): `λ = λ_I` and its continuation, `ε(χ) = i^{-m}`,
    `e(z) = exp(2πi(z + z̄))`, `ω_α`, `η_α`, Theorem I.6.6 and the Remark after it.
  - Bibliography: [22], [43], [44].
- J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and
  L-Functions*, Proc. Sympos. Pure Math. 33, Part II (1979), 3–26. Source
  `tate-1979-number-theoretic-background`: (3.2.1) and (3.2.5), p. 13 (PDF p. 22).
- Library definitions used: `principalSeries`, `kFiniteFunctions` and `unitaryCompact`
  (`Langlands.Representation.Archimedean.StandardModule` and `.GeneralLinear`),
  `complexStandardCharacter` and `complexStandardMeasure` (`Langlands.LocalFactor.ArchimedeanScaling`),
  `complexTateEpsilon` (`Langlands.LocalFactor.Archimedean.Definitions`),
  `Langlands.Analysis.Meromorphic.IsMeromorphicOn` (`Langlands.Analysis.Meromorphic.AnalyticSystems`),
  `GeneralLinear.permutation` (`Langlands.Group.GL.Maps`), and
  `GeneralLinear.InversionRoot` and `GeneralLinear.inversionCoordinates`
  (`Langlands.Group.GL.InversionUnipotentHaar`).
