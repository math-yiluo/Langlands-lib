# The principle of the constant term for Kazhdan–Patterson Eisenstein series, from two inputs

Module `Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleReduction`,
namespace `Langlands.KazhdanPatterson`.

The theorem `kpEisensteinConstantTermPrinciple_of_inputs` proves

`KPEisensteinLocalRegularizationStatement.{u, w} → KPEisensteinConstantTermDetectionStatement.{u, w}
→ KPEisensteinConstantTermPrincipleStatement.{u, w}`.

The target `KPEisensteinConstantTermPrincipleStatement` (module
`Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleStatement`) is the principle
of the constant term for the continued Eisenstein series `Eis ν f` of Kazhdan and Patterson on a
finite central extension of `GL_r(𝔸_K)`: if near `ν₀` a meromorphic scalar `a / q` times the Borel
constant term of `Eis ν f` is holomorphic, then `a / q · Eis ν f` is holomorphic near `ν₀` and its
values are smooth metaplectic forms. The two input statements are defined in this module and are
not proved in it. The analytic part of the argument is the division theorem
`Langlands.Analysis.Meromorphic.exists_lineJet_division` (module
`Langlands.Analysis.Meromorphic.LineJetDivision`).

All three statements quantify over the same data, with the same names: the number field `K`, `n`,
`r`, the finite group `A`, the cocycle data `D`, `c`, the local topologies, `hOpen`, `hπ`, `hA`, the
lift `σ` of the rational points with `hσ`, the characters `ε` and `ω`, the real exponent `l` with
`IsKPEisensteinCharacter D c σ ε ω` and `IsKPEisensteinExponent D c ω l`, and a function `Eis` with
an open set `U` satisfying the defining properties of the continued Eisenstein series (agreement
with `kpEisensteinSeries D σ (F ν)` for flat families `F` where `l + Re ν` is dominant, and
meromorphy of `ν ↦ Eis ν f g` on `Fin r → ℂ` with domain of holomorphy `U`, for every
`f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω` and every `g`). Below `CT` is
`borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)`, taken with the adelic
topology `D.adelicTopology`, and `∂ⁱ_e G ν` is `lineJet G ν e i`, the `i`-th derivative at
`t = 0` of `t ↦ G (ν + t • e)`.

## The regularization statement

`KPEisensteinLocalRegularizationStatement`: for every `f ∈ 𝓕₀(ω)` and every point `ν₁ : Fin r → ℂ`
there are an open set `W ∋ ν₁`, a function `d` holomorphic on `W` with `∃ᶠ ν in 𝓝 ν₁, d ν ≠ 0`,
and a family `G : (Fin r → ℂ) → D.cocycle.Extension → ℂ` such that

1. `ν ↦ G ν g` is holomorphic on `W` for every `g`;
2. `d ν * Eis ν f g = G ν g` for `ν ∈ W ∩ U` and every `g`;
3. for `ν ∈ W`, every direction `e` and every `j`, `∂ʲ_e G ν` is a smooth metaplectic form
   (`IsKPSmoothMetaplecticForm D σ ε`);
4. `ν ↦ CT (G ν) g` is holomorphic on `W` for every `g`;
5. for `ν ∈ W`, `e` and `j`, `CT (∂ʲ_e G ν) = ∂ʲ_e (μ ↦ CT (G μ)) ν`.

Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series* (1995), specify their finite
central covering and the preimage of the full adelic maximal compact subgroup in I.1.1–I.1.4
(pp.1–4). In IV.1.1–IV.1.2 (pp.135–136) they fix a unitary character of the covering group's
centre, a finite contragredient-stable set of types for that compact preimage, and an orbit of
irreducible cuspidal representations on a lifted standard Levi with the prescribed restriction
of central character. They describe the nonunitary case by tensoring with a character in `X_G`.
For a finite-level section the stabilizer in the finite compact preimage is open and of finite
index. If the section is also finite under the archimedean compact preimage, its orbit under
the full compact preimage spans a finite-dimensional space. Indeed, the two preimages
normalize each other and their product is the full compact preimage, so finitely many finite
compact translates of the archimedean orbit span suffice. One can include the contragredient
types in the resulting finite set.

In the fixed-character family of Chapter IV, Proposition IV.1.11 (a) (p.141) says that the
singularities of the continued Eisenstein operator are carried by a locally finite set of root
hyperplanes in the sense of IV.1.6 (p.138). A finite product `d₀` of sufficiently high powers of
the corresponding affine linear forms makes `d₀ · E` holomorphic locally. Proposition IV.1.9 (d)
(p.140) gives automorphic values, joint smoothness and holomorphic parameter dependence for
holomorphic differential operators applied to the regularized family. Its constant terms
come from applying the operators to the regularized formula of II.1.7. In the Borel
parameters of `GL_r` with `r > 0`, the fixed
central character is preserved by shifts whose coordinates sum to zero. This supplies the
source model on that slice under the hypotheses of Chapter IV. Applying it to the Library
statement requires identifying the inducing data and the covering and checking the Library's
growth condition. The automorphic form definition in I.2.17 (p.37) uses moderate growth of
the function. Item 3 requires the common height exponent of `HasUniformModerateGrowth` for
all enveloping derivatives of each jet.

For general line directions, let `m(ν) = (∑ᵢ νᵢ)/r`, `S(ν) = ν - m(ν) • 1` with `1` the
constant vector of ones, and `δ(g) = |det π(g)|_𝔸` for the cover projection `π`. Given the
continued zero-sum family `E₀`, the full family is `δ(g) ^ m(ν) * E₀(S(ν), f, g)`. The
determinant norm of rational points is one, so the formula holds in the defining sum
(`genuineEisensteinSeries_flat_add_const`) and passes to continuation by uniqueness. The
construction of the full continuation from the zero-sum continuation is
`kpEisensteinContinuationProperties_of_zeroSum`. A regularizing scalar on the slice pulls
back by `S`. The Leibniz rule along `ν + t • e` gives a finite sum of zero-sum jets in
direction `S(e)`, multiplied by `δ(g) ^ m(ν)` and powers of `m(e) * log δ(g)`. These factors
are constant on each left unipotent orbit because the unipotent group has determinant one.
They pass through the constant-term integral. For rank zero the parameter space is a point.

Kazhdan–Patterson, *Metaplectic forms* (Publ. Math. IHÉS 59, 1984), pp.108–109, continue the
series of a `K_𝔸`-smooth section as a meromorphic function with values in slowly increasing
functions. Their Theorem II.1.3 (p.111) gives the functional equations and the holomorphy of
the normalized series on `Ω₊ \ ⋃_{α ∈ Φ⁺} Tα`.

The Library input includes arbitrary smooth finite-level sections in `𝓕₀(ω)`. The section
"General smooth sections" of the page of `KPEisensteinConstantTermPrincipleStatement`
describes the required uniform continuation estimate. A common local scalar clears the
poles across the archimedean compact types, and the regularized family has a common finite
level. On compact parameter sets, its enveloping derivatives are bounded by constants
times a common power of the adelic height. The target's page relates this estimate to
Lapid's result for linear adelic groups. The regularization statement requires the
corresponding conclusions for the finite covers under consideration.

## The detection statement

`KPEisensteinConstantTermDetectionStatement`: for every `f ∈ 𝓕₀(ω)`, every open set `W`, every `d`
holomorphic on `W` and every family `G` with items 1–3 above on `W`, every `ν ∈ W`, direction `e`,
`N : ℕ` and `b : ℕ → ℂ`: if `∑ i < N, b i * CT (∂ⁱ_e G ν) g = 0` for every `g`, then
`∑ i < N, b i * ∂ⁱ_e G ν g = 0` for every `g`.

The combination of constant terms is written as a sum of the constant terms of the jets, so the
statement does not use the linearity of `borelConstantTerm`.

Mœglin–Waldspurger, Proposition I.3.4 (pp.45–46), gives almost-everywhere vanishing for a
measurable function of moderate growth on `G(k)\G` whose cuspidal components along all standard
parabolic subgroups vanish, including the component along `G`. Continuity of the smooth
combination `φ = ∑ b i ∂ⁱ_e G ν` and full support of the quotient measure then give pointwise
vanishing. The Borel cuspidal component vanishes because the Borel constant term of `φ`, the
sum of the Borel terms of the jets with the same coefficients, vanishes by hypothesis.

In the fixed-type, fixed-character setting, the constant term formula II.1.7 (pp.91–93)
along a standard parabolic `P'` gives a sum of Eisenstein series on its Levi `M'` induced
from the minimal Levi. Continuing this sum, multiplying by `d₀` and differentiating on the
zero-sum slice gives the constant terms of the regularized jets. By IV.1.9 (b)(ii) and (d)
(p.140) these jets have zero cuspidal components along `P'` when `M'` is larger than the
minimal Levi.

For the full family, write `R(ν, g) = δ(g) ^ m(ν) * (d₀ · E₀)(S(ν), f, g)` using the preceding
determinant twist. In the formula for a line jet of `R`, the determinant factor and the
powers of its logarithm pass through the `P'` constant term. The determinant norm is one
on the compact factor of the Iwasawa decomposition, so on this decomposition the
multipliers depend on the split determinant coordinate of `M'`. In the cuspidal pairings
of I.3.4 these multipliers can be absorbed into the smooth compactly supported
split-coordinate factor of the test function, preserving compact support there and
cuspidality on the norm-one group. The zero-sum vanishing therefore gives the vanishing
for the full-direction operator jets in this comparison.

For a sectionwise regularization `G` as in the statement, uniqueness of pointwise meromorphic
continuation gives the local holomorphic identity `(d₀ ∘ S) G = d R` in positive rank.
In any direction where the operator regularizer `d₀ ∘ S` has finite order `k` on the line
through `ν`, differentiating to orders `k` through `k + j` expresses `∂ʲ_e G ν` recursively
as a finite linear combination of the jets of `R`. Such
directions contain the open set where its first nonzero homogeneous Taylor term at `ν`
is nonzero. The jets of a given order depend polynomially on the direction. Evaluation
of these polynomials at any direction is a linear combination of finitely many evaluations
from that open set, so cuspidal vanishing holds for the jets in every direction.

For arbitrary smooth finite-level sections, the scope of I.3.4 already includes measurable
functions of moderate growth. The vanishing of nonminimal cuspidal components must be
extended beyond the fixed full compact types and fixed-character family of IV.1.9.
One route uses the determinant twist with the `K_∞`-isotypic projections. Constant terms
commute with these projections, and the cuspidal pairings are equivariant for right compact
translation. To use the fixed-type comparison on the projected sections, the projections
of the regularized family must agree with their regularized families. The uniform
continuation estimate in the preceding section is a route to this identification.

## Smooth metaplectic forms

- `isKPSmoothMetaplecticForm_const_mul`: a scalar multiple of a smooth metaplectic form is one.
- `isKPSmoothMetaplecticForm_sum`: for `0 < r`, a finite combination `x ↦ ∑ i < N, b i * φ i x`
  of smooth metaplectic forms is one (membership in the submodule
  `smoothGenuineAutomorphicForms`, which is defined for `0 < r`).

## Proof of the reduction

Fix the data, `ν₀`, `a`, `q` analytic at `ν₀` with `q` not identically zero near `ν₀`,
`f ∈ 𝓕₀(ω)`, and the neighbourhood `W_C` and functions `h_g` of the hypothesis on the constant
term. The regularization statement at `ν₁ = ν₀` gives `W_A`, `d` and `G`. The meromorphy hypothesis
(through `isMeromorphicOn_iff`) gives that `U` is open and dense and that `ν ↦ Eis ν f g` is
holomorphic on `U`.

1. Choose a ball `B = ball ν₀ R` inside `W_A ∩ W_C` on which `a` and `q` are analytic. Neither `d`
   nor `q` vanishes identically on `B`. The set `B ∩ U ∩ {q ≠ 0}` is open and dense in `B`
   (`Dense.open_subset_closure_inter` and `subset_closure_inter_ne_zero`).
2. On `B ∩ U`, `G ν = d ν • Eis ν f`, so `CT (G ν) = d ν • CT (Eis ν f)`
   (`borelConstantTerm_const_mul`). On `B ∩ U ∩ {q ≠ 0}` this gives
   `a ν * CT (G ν) g = (q ν * d ν) * h_g ν`; both sides are holomorphic on `B` (item 4), so the
   equality holds on all of `B` (`Set.EqOn.of_subset_closure`).
3. Put `p = q * d`. It is not identically zero near `ν₀`
   (`exists_mul_ne_zero_of_isOpen_subset`). The detection statement, with item 5, gives the
   hypothesis `hdet` of `exists_lineJet_division` for `G` and `Gc ν = CT (G ν)` on `B`. That
   theorem gives a neighbourhood `W`, a family `H` holomorphic on `W` with `p * H = a * G` on `W`,
   and a direction `e` with every `H ν` a finite combination of the jets `∂ⁱ_e G ν`.
4. Shrink `W` to a ball `W'`. At `ν ∈ W' ∩ U` with `q ν ≠ 0` and `d ν ≠ 0`, the identity
   `q d H = a d Eis` gives `a ν / q ν * Eis ν f g = H ν g`. Both sides are continuous on the open
   set `W' ∩ U ∩ {q ≠ 0}`, in which the points with `d ≠ 0` are dense
   (`subset_closure_inter_ne_zero`), so the identity holds on all of it.
5. Every `H ν`, `ν ∈ W'`, is a smooth metaplectic form: for `0 < r` by item 3 and
   `isKPSmoothMetaplecticForm_sum`; for `r = 0` the space `Fin 0 → ℂ` is a point, so `e = 0`, the
   jets of order `i ≥ 1` vanish, and `H ν` is a multiple of `∂⁰_e G ν = G ν`
   (`isKPSmoothMetaplecticForm_const_mul`).

## Provenance

The inputs isolate the local analytic properties and the vanishing criterion through cuspidal
components used by the reduction. Their source model is Mœglin–Waldspurger IV.1.6, IV.1.9
(b)(ii), (c), (d), and IV.1.11 (a) for the fixed central character, cuspidal datum and finite
full adelic compact types, with I.3.4 and II.1.7 for detection and the continuation of
Kazhdan–Patterson (pp.108–109) for the metaplectic series. The full line directions introduce
the determinant twist and its derivatives, and the smooth finite-level scope requires the
additional uniform comparison described above. The proof of the conditional reduction uses
division along complex lines.
