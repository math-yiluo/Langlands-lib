# Convergence of the Kazhdan–Patterson Eisenstein series

The module `Langlands.Covering.KazhdanPatterson.KPEisensteinConvergenceStatement` states three
properties of the Eisenstein series `kpEisensteinSeries` of
`Langlands.Covering.KazhdanPatterson.KPEisensteinSeries` in the range where it converges
absolutely: the left invariance of the induced functions under the lifted rational Borel
subgroup, absolute convergence uniform on compact sets, and the automorphy of the sum. The
statements are `Prop`-valued definitions; this file proves none of them. All declarations are in
the namespace `Langlands.KazhdanPatterson`.

## Setting

Each statement quantifies over the data of `KPEisensteinSeries`: a number field `K` in universe
`u`, a positive integer `n` (`[NeZero n]`), a natural number `r`, a commutative group `A` in
universe `w`, a `RestrictedProductCocycleData` `D` of local central extensions of `GL_r(K_v)` by
`A`, trivial on the tame levels `adelicTameLinearLevel`, an integer `c`, topologies on the local
extensions making them topological groups, the hypotheses `hOpen` (the lifted levels are open at
almost every place) and `hπ` (the local projections are local homeomorphisms), `hA` (every
element of `A` is killed by `n`), and a homomorphism `σ : RationalGL K r →* D.cocycle.Extension`
with `hσ` (it lifts the rational embedding). The adelic cover `D.cocycle.Extension` carries the
quotient topology `D.adelicTopology`. The last two statements also assume `[Finite A]`, and take
a character `ε : A →* ℂˣ`, a homomorphism `ω : kpPowerCenterPreimage D c →* ℂˣ` and `λ : Fin r → ℝ`
(written `l` in Lean) with

- `IsKPEisensteinCharacter D c σ ε ω`: `ω` is continuous, `ω(inl a) = ε(a)` for the coefficients,
  and `ω` is trivial on the elements of `H̃_{n,𝔸} Z̃_𝔸` of the form `σ(t)` with `t` rational
  diagonal;
- `IsKPEisensteinExponent D c ω λ`: `‖ω(m)‖ = ∏ᵢ ‖tᵢ‖^{λᵢ}` when `m` lies over the diagonal
  matrix with idele entries `t`;
- `IsKPEisensteinDominant λ`: `λᵢ - λᵢ₊₁ > 1` for consecutive coordinates, that is, `λ - ρ` lies
  in the open dominant Weyl chamber, `ρ` the half sum of the positive roots.

Write `𝓕₀(ω)` for `kpEisensteinSections D c σ hOpen hπ hA hσ ω`.

## The statements

- `KPEisensteinSectionsBorelInvariance`: for every `ω`, with no hypothesis on it, every
  `f ∈ 𝓕₀(ω)` satisfies `f(σ(γ) g) = f(g)` for every `γ` in the standard Borel subgroup of
  `GL_r(K)`, the parabolic subgroup `(BlockShape.singletons r).parabolic K` of upper triangular
  matrices, and every `g` in the cover. This is the hypothesis of `genuineEisensteinSeries_term_eq`
  and `genuineEisensteinSeries_rational_mul` of `Langlands.Covering.GenuineEisensteinSeries`: given
  it, the terms `f(σ(γ) g)` of the Eisenstein series do not depend on the representative `γ` of
  the coset in `B(K) \ GL_r(K)`, and the series is left invariant under `σ(GL_r(K))`.
- `KPEisensteinAbsoluteConvergence`: under the three hypotheses on `ε`, `ω` and `λ`, for every
  `f ∈ 𝓕₀(ω)` and every subset `C` of the cover compact for `D.adelicTopology`, there is a
  summable function `b : RationalParabolicCosets K (BlockShape.singletons r) → ℝ` with
  `‖f(σ(γ̄) g)‖ ≤ b(γ)` for every coset `γ` of `B(K) \ GL_r(K)`, its representative
  `γ̄ = Quotient.out γ`, and every `g ∈ C`. This is normal convergence on compact sets: the sum
  over the cosets of the suprema on `C` of the absolute values of the terms is finite. In
  particular the series converges absolutely, uniformly on `C`, and `kpEisensteinSeries D σ f` is
  its sum.
- `KPEisensteinSmoothAutomorphy`: under the same hypotheses, for every `f ∈ 𝓕₀(ω)`, the function
  `kpEisensteinSeries D σ f`, that is `g ↦ ∑_{γ ∈ B(K) \ GL_r(K)} f(σ(γ) g)`, satisfies
  `IsKPSmoothMetaplecticForm D σ ε` of `Langlands.Covering.KazhdanPatterson.KPMetaplecticForms`:
  it is a smooth genuine automorphic form on the cover for the character `ε` and the lift `σ`. It
  is continuous, genuine for `ε`, left invariant under `σ(GL_r(K))`, of finite level, smooth in the
  archimedean directions, finite under the centre of the enveloping algebra of the archimedean
  group, and of uniform moderate growth.
- `KPEisensteinConvergenceStatement` is the conjunction of the three at the universe levels `u`
  and `w`.

## Comparison with the sources

Kazhdan and Patterson (§II.1, p. 109) define `E(g, ω, f) = ∑_{γ ∈ B*_k \ G*_k} f₀(γ g)` for
`f₀ ∈ 𝓕₀(ω)` and `σ(ω) - ρ` in the dominant Weyl chamber, and state that it converges
absolutely there. On p. 107 they observe that the projection of their adelic cover is a finite
covering map, so that the consequences of reduction theory (Borel and Harish-Chandra; Harder)
hold for the discrete subgroup `G*_k`, and that the assumptions of the theory of Eisenstein
series (Harder; Langlands; Morris) are fulfilled. The convergence theorem for finite central
coverings is stated in Mœglin and Waldspurger II.1.5: for a finite central
covering of `G(𝔸)` (I.1.1) to which `G(k)` lifts (I.1.3 (1)) and in which the unipotent radicals
`U(𝔸)` lift canonically (I.1.3 (3)), the Eisenstein series of a cuspidal datum converges normally
for `g` in a compact set when its real exponent `λ` lies in the cone
`⟨λ, α̌⟩ > ⟨ρ_P, α̌⟩` (`α ∈ Δ⁺(T_M, G)`), and the sum then defines an automorphic form. For
`M = M₀`, the minimal Levi subgroup, every datum is cuspidal, and they refer to Godement's
Bourbaki exposé for the proof. For the Borel subgroup of `GL_r` the cone is
`λᵢ - λᵢ₊₁ > 1`, whether `α` runs over the simple roots or over all positive roots, since every
positive coroot is a sum of simple coroots and `⟨λ - ρ, ·⟩` is linear.

The formulation here is derived from these sources in the following respects.

- **Number fields.** Kazhdan and Patterson (§II.1, p. 107) work over a global field containing
  `n` distinct `n`-th roots of unity, and Mœglin and Waldspurger II.1.5 (p. 86) also treat
  function fields. The three statements quantify over number fields only; their function-field
  analogues are not stated here. The Kazhdan–Patterson ledger
  `notes/covering/kazhdan-patterson-local-ledger.md` records this scope.
- **Covers.** The statements hold for every `D` with finite coefficient group, not only for the
  two Kazhdan–Patterson covers. Under `hOpen` and `hπ`, `kpNumberFieldAdelicProjection_isLocalHomeomorph`
  shows that the projection is a local homeomorphism and
  `RestrictedProductCocycleData.adelic_isTopologicalGroup` that the cover is a topological group.
  The kernel is the finite central subgroup of coefficients, so the cover is a finite central
  covering in the sense of Mœglin and Waldspurger, and `σ` lifts `GL_r(K)`.
- **Exponents.** The source's exponent is `σ(ω)` together with the determinant exponent `τ`; in
  diagonal coordinates `λ = σ(ω) + τ (1, …, 1)`, and the pairing of `λ - ρ` with a simple coroot
  is that of `σ(ω) - ρ`, as explained on the page of `KPEisensteinSeries`. The function
  `m ↦ m^{-ρ} f(m g)` on the preimage of the torus has real exponent `λ`, which is the real part
  of Mœglin and Waldspurger's exponent.
- **Normal convergence.** Mœglin and Waldspurger's normal convergence on a compact set `C` is the
  finiteness of `∑_γ sup_{g ∈ C} |f(σ(γ̄) g)|`; the Lean statement asks for a summable majorant
  `b`, which is equivalent. The majorant formalizes convergence on compact sets of the cover at
  a fixed character `ω` and a fixed section `f`. Mœglin and Waldspurger II.1.5 also give
  uniformity for the parameter in a neighbourhood, and Kazhdan and Patterson (p. 109) state that
  the convergence is locally uniform and that the sum is analytic in `ω` with values in the slowly
  increasing functions. The Lean statement asserts neither.
- **Sections.** Kazhdan and Patterson (p. 108) define `𝓕₀(ω)` as the space of right
  `K̃_𝔸`-smooth functions with the transformation law: smooth in the archimedean compact variable
  and right invariant under an open subgroup of the lifted finite compact group. The Lean space
  `kpEisensteinSections` is the number-field realization of this space. It asks for continuity,
  archimedean smoothness and finite level, and the page of `KPEisensteinSeries` shows that these
  conditions agree with right `K̃_𝔸`-smoothness for functions with the transformation law. So the
  input of the statements is the section space of Kazhdan and Patterson. The sections of Mœglin
  and Waldspurger II.1.5 are instead automorphic forms in the sense of I.2.17 (printed p. 37),
  which are also finite under the maximal compact subgroup.
- **Smooth automorphic forms.** Mœglin and Waldspurger II.1.5 conclude that the sum is an
  automorphic form in the sense of I.2.17: of moderate growth, smooth, finite under the maximal
  compact subgroup and finite under the centre of the enveloping algebra. Kazhdan and Patterson
  (p. 109) state that it is slowly increasing. The conclusion `IsKPSmoothMetaplecticForm` is a
  derived assertion: a smooth automorphic form in the sense of `IsSmoothGenuineAutomorphicForm` of
  `Langlands.Covering.GenuineAutomorphicForms`. It requires finiteness under the centre of the
  enveloping algebra and moderate growth with one exponent for all derivatives, but not finiteness
  under the compact subgroup, which fails for a general smooth section. The proof sketched below
  derives it from the majorant and from the action of the centre on `𝓕₀(ω)`.

The left invariance under `σ(B(K))` is implicit in the sources, which sum over `B*_k \ G*_k`.

## The expected proof

**Borel invariance.** Write `γ = t u` with `t` rational diagonal and `u` rational upper
unitriangular. The unitriangular group is generated by the rational points of the unipotent
radicals of the standard maximal block parabolic subgroups, and on those points `σ` agrees with
the lifts of the family `kpNumberFieldUnipotentLiftFamily` (`UnipotentLiftFamily.lift_rational`
of `Langlands.Covering.GenuineConstantTerms`), under which `f` is left invariant. The rational
torus law of `𝓕₀(ω)` handles `σ(t)`. No property of `ω` is used.

**A majorant.** Since `|ε| = 1` on the finite group `A`, `|f|` is invariant under the coefficients
and is a function `F` on `GL_r(𝔸_K)`. For `t` in the group `T(K) T_n(𝔸) Z(𝔸)`, the product of the
rational diagonal matrices and `kpPowerCenterImage K r n c`, the transformation law and the
product formula give `F(t u g) = ∏ᵢ ‖tᵢ‖^{λᵢ} δ_B^{1/2}(t) F(g)` for `u` upper unitriangular.
The quotient of the adelic diagonal torus by this group and by its intersection with the standard
maximal compact subgroup `K_𝔸` is finite: positive archimedean coordinates are `n`-th powers, so
the quotient is a quotient of `(Cl_K)^r`, `Cl_K` the class group. With the Iwasawa decomposition
`g = t(g) u k` and the boundedness of the continuous `f` on the compact preimages of finitely many
sets `t_j K_𝔸`, this gives `F(g) ≤ M_f Φ_λ(g)` with
`Φ_λ(g) = ∏ᵢ ‖t(g)ᵢ‖^{λᵢ} δ_B^{1/2}(t(g))`, which does not depend on the choice of `t(g)`.

**Convergence.** `Φ_λ` is left invariant under `B(K)`, and for a compact subset `C'` of
`GL_r(𝔸_K)` there is `M_{C'}` with `Φ_λ(g c) ≤ M_{C'} Φ_λ(g)` for all `g` and `c ∈ C'`. By
Godement's theorem for `GL_r(𝔸_K)` (the linear case of Mœglin and Waldspurger II.1.5),
`∑_{γ ∈ B(K) \ GL_r(K)} Φ_λ(γ)` is finite when `λᵢ - λᵢ₊₁ > 1`. So
`b(γ) = M_f M_{C'} Φ_λ(γ̄)`, with `C'` the compact image of `C` in `GL_r(𝔸_K)`, is a summable
majorant on `C`.

**Automorphy.** For an element `X` of the enveloping algebra of the archimedean group, the right
derivative `R(X) f` lies again in `𝓕₀(ω)`: the left law commutes with right derivatives, finite
level is preserved, and near each point `f` is a smooth function of the archimedean variable only,
so `R(X) f` is continuous. The majorant applies to `R(X) f` with the same `λ`, so the series may be
differentiated termwise and `R(X) kpEisensteinSeries D σ f = kpEisensteinSeries D σ (R(X) f)`.
The centre of the enveloping algebra acts on `𝓕₀(ω)` by the scalars of the infinitesimal character
of `ω δ_B^{1/2}`: the identity component of the preimage of the archimedean diagonal torus lies in
`H̃_{n,𝔸} Z̃_𝔸`, since positive real numbers and all complex numbers are `n`-th powers, and the
Harish-Chandra projection reduces a central element to the torus modulo the left action of the
unipotent radical. Hence the sum is finite under the centre.

**Uniform moderate growth.** Fix `X`. The majorant step applied to `R(X) f` gives a constant
`M_X` with `|R(X) f(σ(γ) g)| ≤ M_X Φ_λ(γ ḡ)` for every `γ` and every `g`, where `ḡ` is the
projection of `g` to `GL_r(𝔸_K)`. Summing this pointwise comparison over
`B(K) \ GL_r(K)` bounds `|R(X) kpEisensteinSeries D σ f (g)|` by `M_X E(ḡ, λ)`, where
`E(ḡ, λ) = ∑_γ Φ_λ(γ ḡ)` is the positive spherical Eisenstein series of `GL_r(𝔸_K)`. Godement's
theorem also gives that `E(·, λ)` has moderate growth: `E(ḡ, λ) ≤ M ‖ḡ‖^N` for constants `M` and
`N` depending only on `λ`. The constant `M_X M` depends on the derivative `X`, while the exponent
`N` comes from the same spherical series for all derivatives, which is uniform moderate growth.

**Genuineness and invariance.** Genuineness follows from `ω(inl a) = ε(a)` and the
centrality of the coefficients, and left invariance under `σ(GL_r(K))` from the Borel invariance
and `genuineEisensteinSeries_rational_mul`.

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), registered
  source `kazhdan-patterson-1984-metaplectic-forms`,
  [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770): §II.1, printed p. 107 (PDF
  p. 74), the projection of the adelic cover is a finite covering map, so reduction theory and
  the theory of Eisenstein series apply; printed p. 108 (PDF p. 75), the space `𝓕₀(ω)`; printed
  p. 109 (PDF p. 76), the Eisenstein series `E(g, ω, f)` and its definition for `σ(ω) - ρ` in the
  dominant Weyl chamber.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press, 1995, chapter collection registered as
  `moeglin-waldspurger-1995-spectral-decomposition`: I.1.1, printed p. 2 (PDF p. 2 of the chapter
  file `05.1_pp_1_18_Hypotheses_and_general_notation.pdf`, registered as
  `moeglin-waldspurger-1995-hypotheses-notation`), finite central coverings; I.1.3 (1) and (3),
  printed pp. 3–4 (PDF pp. 3–4 of that file), the lift of `G(k)` and the canonical lift of
  `U(𝔸)`; II.1.5, printed pp. 85–86 (PDF pp. 8–9 of the chapter file
  `06.1_pp_78_100_Definitions.pdf`, registered as `moeglin-waldspurger-1995-eisenstein-definitions`),
  normal convergence of Eisenstein series on compact sets in the cone `⟨λ, α̌⟩ > ⟨ρ_P, α̌⟩` and
  the automorphy of the sum, proved for
  `M = M₀` in R. Godement, *Introduction à la théorie de Langlands*, Séminaire Bourbaki, exposé
  321 (February 1967, seminar year 1966/67), §3, Theorem 3, printed pp. 125–127, cited there as
  [G]; I.2.17, printed p. 37 (PDF p. 20 of the chapter file
  `05.2_pp_18_40_Automorphic_forms_growth_constant_terms.pdf`, registered as
  `moeglin-waldspurger-1995-growth-and-constant-terms`,
  [DOI 10.1017/CBO9780511470905.004](https://doi.org/10.1017/CBO9780511470905.004)), automorphic
  forms: moderate growth, smoothness, finiteness under the maximal compact subgroup and under the
  centre.

The statements are derived. They restate the convergence theorem of the sources, over number
fields, for the Eisenstein series `kpEisensteinSeries` of a general cover with finite
coefficients, in the diagonal coordinates of `KPEisensteinSeries`. The input is the
number-field realization of the compact-smooth section space of Kazhdan and Patterson (p. 108).
Normal convergence on compact sets at a fixed character is written as a summable majorant. The
smooth automorphic form in the conclusion is derived from the automorphy of Mœglin and
Waldspurger, which concerns their compact-finite sections. The Borel invariance makes explicit
the well-definedness of the sum over `B(K) \ GL_r(K)`. PDF page numbers count from one.
