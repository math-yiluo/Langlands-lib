# The constant term of the Kazhdan–Patterson Eisenstein series

The module `Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermStatement` states the
formula of Kazhdan and Patterson (Proposition II.1.2) for the constant term along the Borel
subgroup of the Eisenstein series `kpEisensteinSeries` of
`Langlands.Covering.KazhdanPatterson.KPEisensteinSeries`, in the range where the series converges
absolutely. The statement is a `Prop`-valued definition; this file does not prove it. It is in
the namespace `Langlands.KazhdanPatterson`.

## Setting

`KPEisensteinConstantTermStatement` quantifies over the same data as
`KPEisensteinAbsoluteConvergence` of
`Langlands.Covering.KazhdanPatterson.KPEisensteinConvergenceStatement`, whose page describes them:
a number field `K` in universe `u`, a positive integer `n`, a natural number `r`, a finite
commutative group `A` in universe `w`, a `RestrictedProductCocycleData` `D` of local central
extensions of `GL_r(K_v)` by `A` with the topological hypotheses `hOpen` and `hπ`, `hA` (every
element of `A` is killed by `n`), an integer `c`, a lift `σ` of `GL_r(K)` with `hσ`, a character
`ε : A →* ℂˣ`, a homomorphism `ω : kpPowerCenterPreimage D c →* ℂˣ` and `λ : Fin r → ℝ` (written
`l` in Lean) with `IsKPEisensteinCharacter D c σ ε ω`, `IsKPEisensteinExponent D c ω λ` and
`IsKPEisensteinDominant λ` (`λᵢ - λᵢ₊₁ > 1`, that is, `λ - ρ` in the open dominant Weyl
chamber). Write `𝓕₀(ω)` for `kpEisensteinSections D c σ hOpen hπ hA hσ ω`. In addition it
assumes

- `[CompactSpace (AdeleQuotient K)]`: `𝔸_K / K` is compact, which is true for every number field
  and is needed for the Haar probability measures in the constant term;
- a measure `μ` on the Borel σ-algebra of `𝔸_K` with `IsCovolumeOneAdeleHaar μ`: an additive
  Haar measure for which `𝔸_K / K` has volume one (of
  `Langlands.Covering.GenuineBorelConstantTerm`; at most one measure qualifies).

The unipotent lifts are `U = kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ` of
`Langlands.Covering.KazhdanPatterson.KPMetaplecticForms`, the lifts with respect to which
`𝓕₀(ω)` is defined, and the cover carries its topology `D.adelicTopology`.

## The statement

`KPEisensteinConstantTermStatement`: for every `f ∈ 𝓕₀(ω)` and every `g` in the cover
`D.cocycle.Extension`,

- for every permutation `w` of `Fin r`, the function
  `borelIntertwiningIntegrand U w f g : (permutationInversions r w⁻¹ → 𝔸_K) → ℂ`,
  `Y ↦ f(σ(P_w)⁻¹ ñ(Y) g)`, is integrable for the product `Measure.pi` of copies of `μ`; and
- `borelConstantTerm U (kpEisensteinSeries D σ f) g = ∑_w borelIntertwiningIntegral U μ w f g`,
  the sum over all permutations `w` of `Fin r`.

Here, in the notation of `Langlands.Covering.GenuineBorelConstantTerm`, `P_w` is the permutation
matrix sending `e_b` to `e_{w b}`, `permutationInversions r w⁻¹` (of
`Langlands.Group.GL.UpperBruhatFiltration`) the set of positions `(i, j)` with `i < j` and
`w⁻¹ j < w⁻¹ i`, which are the coordinates of `N_w = N ∩ P_w N⁻ P_w⁻¹`, and `ñ(Y)` the lift
through `U` of the element of `N_w(𝔸_K)` with coordinates `Y`. The left side is the constant
term along the unipotent radical `N` of the upper triangular Borel subgroup, computed as iterated
averages over the column blocks for the Haar probability measures. The kernel of the projection
of the cover is central and killed by `n`, so the block lifts `U.lift` are the restrictions of the
canonical lift of `N(𝔸_K)` (they are compatible in the sense of the page of
`GenuineBorelConstantTerm`). Hence for the continuous function `kpEisensteinSeries D σ f`, left
invariant under `σ(GL_r(K))`, the left side is `∫_{N(K) \ N(𝔸_K)} E(n g, ω, f) dn`, as explained
on that page. Since
the integrands are integrable, each `borelIntertwiningIntegral` on the right is the convergent
integral `I_w f(g) = ∫_{N_w(𝔸_K)} f(σ(P_w)⁻¹ ñ g) dn`.

## Comparison with the sources

Kazhdan and Patterson (§II.1, pp. 109–110) normalize the Haar measure on `𝔸_K` to be self-dual
for a character trivial on `K`, so that `meas(𝔸_K / K) = 1`, take Tamagawa measures on the other
adelic groups, and state in Proposition II.1.2 that
`∫_{N₊(K) \ N₊(𝔸)} E(n g, ω, f₀) dn = ∑_{w ∈ W} I_w(f₀)(g)`, where
`I_w(f₀)(g) = ∫_{N_w} f₀(w⁻¹ n g) dn` and `N_w = N₊(w)` corresponds to the positive roots `α`
with `w⁻¹ α < 0`. Their proof uses the Bruhat decomposition, the left invariance of `f₀` under the
lifted unipotent radical, and the fact that the measure on `N_w` is a product of self-dual
measures. Mœglin and Waldspurger prove the same formula for finite central coverings with lifts
of `G(k)` and canonical lifts of the unipotent radicals: II.1.6 defines the intertwining integral
`M(w, π)φ(g) = ∫ φ(w⁻¹ u g) du` over `(U'(k) ∩ w U(k) w⁻¹) \ U'(𝔸)` and proves its absolute
convergence through the upper bound by the Eisenstein series, and II.1.7 computes the constant
term of an Eisenstein series as a sum of intertwining integrals; for the Borel subgroup the
Eisenstein series of the Levi subgroups in that formula are trivial.

The formulation here is derived from these sources in the following respects.

- **Covers.** As for the convergence statement, it holds for every `D` with finite coefficient
  group, not only for the two Kazhdan–Patterson covers.
- **Range.** The Eisenstein series is the sum `kpEisensteinSeries`, which equals `E(g, ω, f)` in
  the range of absolute convergence of `KPEisensteinAbsoluteConvergence`; the statement assumes
  that range. Kazhdan and Patterson state the proposition for the series defined there, before
  its meromorphic continuation.
- **Convergence of `I_w`.** The integrability of the integrands, implicit in the source, is part
  of the conclusion. It follows from the absolute convergence of the series, as in Mœglin and
  Waldspurger II.1.6: the unfolding below applied to `|f|` bounds `∑_w ∫ |f(σ(P_w)⁻¹ ñ g)| dn` by
  `∫_{N(K) \ N(𝔸_K)} ∑_γ |f(σ(γ) n g)| dn`, which is finite.
- **Weyl group.** The Weyl group `W` of the diagonal torus of `GL_r` is identified with the
  permutations of `Fin r` through the permutation matrices `P_w`, and `σ(P_w)` represents `w` in
  `σ(GL_r(K))`. The functions of `𝓕₀(ω)` are left invariant under `σ` of the rational diagonal
  torus (`rationalTorusInvariantFunctions`), so the rational representative does not matter.
- **Measures.** The Haar probability measure on `N(K) \ N(𝔸_K)` is the Tamagawa measure of the
  source. On `N_w(𝔸_K)` the statement uses the product of copies of `μ` in the coordinates
  `permutationInversions r w⁻¹`. As `μ` is an additive Haar measure (`IsCovolumeOneAdeleHaar`),
  this product is a Haar measure of `N_w(𝔸_K)`; for `μ` the self-dual measure it is the product
  of self-dual measures of the source.
- **Constant term.** The left side is `borelConstantTerm`, the iterated average over the column
  blocks, rather than a single integral over `N(K) \ N(𝔸_K)`. The two agree for the continuous,
  `σ(GL_r(K))`-invariant function `E(·, ω, f)` because the block lifts are compatible (page of
  `GenuineBorelConstantTerm`). For general lift families they can differ.

This module covers the displayed constant-term identity of Proposition II.1.2, together with the
integrability of each term. It leaves two assertions of the proposition outside its scope: the
target space, that `I_w` maps `𝓕₀(ω)` to `𝓕₀(wω)`, which the source states before the defining
formula; and the local factorization, that for factorizable `f` the operator `I_w` is the tensor
product of the local intertwining operators of §I.2 or §I.6, which the source states in its
"Moreover" clause.

## The expected proof

1. By `KPEisensteinAbsoluteConvergence` and `KPEisensteinSmoothAutomorphy`, `E = E(·, ω, f)` is
   continuous and left invariant under `σ(GL_r(K))`. The kernel of the projection of the cover is
   central and killed by `n`, so lifts of unipotent subgroups are unique
   (`IsUnipotentLift.unique`). Hence the canonical lift `ñ` of `N(𝔸_K)` (Mœglin–Waldspurger
   I.1.3 (3)) restricts to `U.lift` on each block radical, so it is the column product
   `borelUnipotentLift U`. Conjugation by `σ` of rational permutation matrices maps it to the lift
   of the conjugate subgroup, and `borelConstantTerm U E g` is `∫_{N(K) \ N(𝔸_K)} E(ñ g) dn` by
   Fubini's theorem.
2. The Bruhat decomposition `GL_r(K) = ⊔_w B(K) P_w⁻¹ N_w(K)`, with uniqueness of the factor in
   `N_w(K)`, and the left invariance of `f` under `σ(B(K))` (`KPEisensteinSectionsBorelInvariance`)
   give `E(h) = ∑_w ∑_{ν ∈ N_w(K)} f(σ(P_w)⁻¹ σ(ν) h)`.
3. As `N(K) \ N(𝔸_K)` is compact and the series converges absolutely and uniformly on compact
   sets, summation and integration may be exchanged.
4. Fix `w` and write `H = N'_w = N ∩ P_w N P_w⁻¹` and `V = N_w`, so that `N = H V` with unique
   factors, over `K` and over `𝔸_K`. Put `F(n) = f(σ(P_w)⁻¹ ñ g)` for `n ∈ N(𝔸_K)`. The term of
   `w` in step 2, at `h = ñ g`, is `∑_{ν ∈ V(K)} F(ν n)`. Since `V(K)` is a set of representatives
   of `H(K) \ N(K)`, the rational sum unfolds first:
   `∫_{N(K) \ N(𝔸_K)} ∑_{ν ∈ V(K)} F(ν n) dn = ∫_{H(K) \ N(𝔸_K)} F(n) dn`. In the coordinates
   `n = h v` the quotient `H(K) \ N(𝔸_K)` is `(H(K) \ H(𝔸_K)) × V(𝔸_K)`, with the product of the
   measures given by the triangular multiplication coordinates. Only now is the left invariance
   under `H(𝔸_K)` used: for `h ∈ H(𝔸_K)` the element `P_w⁻¹ h P_w` lies in `N(𝔸_K)`, under whose
   lift `f` is left invariant, so `F(h v) = F(v)`. As `H(K) \ H(𝔸_K)` has volume one, the
   integral is `∫_{V(𝔸_K)} F(v) dv`, for the product of copies of `μ`, since `μ` gives
   `𝔸_K / K` volume one. The left invariance under `H(𝔸_K)` cannot be applied to the rational sum
   before unfolding: conjugation by `h ∈ H(𝔸_K)` does not preserve `V(K)`. For example, for
   `r = 3` and `w⁻¹` sending `0, 1, 2` to `1, 2, 0`, `h(x) = 1 + x e₀₁` lies in `H` and
   `v(y, z) = 1 + y e₁₂ + z e₀₂` in `V`, and `h(x)⁻¹ v(1, 0) h(x) = v(1, -x)`, which is not
   rational for `x ∉ K`. The same unfolding applied to `|F|` gives the integrability assertion.

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), registered
  source `kazhdan-patterson-1984-metaplectic-forms`,
  [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770), §II.1: printed p. 109 (PDF
  p. 76), the self-dual Haar measure on `𝔸_K` with `meas(𝔸_K / K) = 1` (citing Weil, *Basic
  Number Theory*, VII-2, Cor. 2 to Thm. 1); top of printed p. 110 (PDF p. 77), Tamagawa
  measures on the other adelic groups; printed p. 110 (PDF p. 77), Proposition II.1.2 and its
  proof.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press, 1995, chapter collection registered as
  `moeglin-waldspurger-1995-spectral-decomposition`. Chapter file
  `05.1_pp_1_18_Hypotheses_and_general_notation.pdf`, registered as
  `moeglin-waldspurger-1995-hypotheses-notation`,
  [DOI 10.1017/CBO9780511470905.003](https://doi.org/10.1017/CBO9780511470905.003): I.1.3 (3),
  printed p. 4 (PDF p. 4), the canonical lift of `U(𝔸)` for the unipotent radical `U` of a
  parabolic subgroup defined over `k`. Chapter file `06.1_pp_78_100_Definitions.pdf`, registered
  as `moeglin-waldspurger-1995-eisenstein-definitions`,
  [DOI 10.1017/CBO9780511470905.007](https://doi.org/10.1017/CBO9780511470905.007): II.1.6,
  printed pp. 87–88 (PDF pp. 10–11), the intertwining integral `M(w, π)`, its domain of absolute
  convergence and the bound by the Eisenstein series; II.1.7, printed pp. 91–93 (PDF pp. 14–16), the constant terms of Eisenstein
  series as sums of intertwining integrals.

The statement is derived: it restates Proposition II.1.2, over number fields, for the Eisenstein
series `kpEisensteinSeries` of a general cover with finite coefficients, in the range of absolute
convergence, with the convergence of the intertwining integrals made explicit, the Weyl group
realized by permutation matrices, the Haar measures fixed by the volume of `𝔸_K / K`, and the
constant term computed as iterated block averages. PDF page numbers count from one.
