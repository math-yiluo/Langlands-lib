# The finite expansions of the Whittaker coefficients of the exceptional residues

The module `Langlands.Covering.KazhdanPatterson.KPThetaWhittakerFiniteExpansion` states the two
steps of the proof of Theorem II.2.2 of Kazhdan and Patterson, *Metaplectic forms*, Publ. Math.
IHÉS 59 (1984), §II.2, pp. 118–120, as corrected in their *Corrections to: Metaplectic forms*,
Publ. Math. IHÉS 62 (1985), p. 419. The limit formula of that theorem is `KPThetaWhittakerStatement`
in `Langlands.Covering.KazhdanPatterson.KPThetaWhittakerStatement`. The two steps are:

1. the **finite expansion** (p. 119): for every large finite set `S` of places, the Whittaker
   coefficient of the residue is a finite sum of Jacquet integrals over the places of `S`, with a
   coefficient function `c_S`;
2. the **compatibility in `S`** (pp. 119–120, with the Corrections):
   `c_S(η) T(S) = c_{S'}(η) T(S')` for large `S ⊆ S'`.

These are steps inside the proof of Theorem II.2.2, not numbered results of the paper. This file
states them and does not prove them.

## Sources

- Kazhdan–Patterson, *Metaplectic forms*. §II.2, pp. 118–120 (PDF pp. 85–87): the set `S`, the
  Whittaker functional `λ_𝔸` and the map `J` (p. 118); `V(S)`, `H̃_𝔸(S)`, `H̃_{*,𝔸}(S)`, `c_S`,
  the relations `(*)` and the compatibility of the `c_S` (p. 119); Theorem II.2.2 (p. 120).
  §II.1, p. 109: the correspondence `f₀(g) = ∑_{h ∈ H*_{n,k} Z*_k \ H*_k} f_*(hg)` between
  `𝓕₀(ω)` and `𝓕_*(ω_*)`. §I.3, pp. 74–76: the Jacquet integrals `λ_η` (p. 74), Lemma I.3.1
  (their separation, p. 74, proved on p. 75 with a small open compact subgroup), Lemma I.3.2
  (`dim Wh(V(ω')) = Card(H̃_* \ H̃)`, by Bernstein–Zelevinsky, *Induced representations of
  reductive p-adic groups*, Theorem 5.2, and the `λ_η` span `Wh(V(ω'))` when `ω` is dominant,
  p. 75); both lemmas concern a non-archimedean local field. Further: the coefficients
  `τ(w, ω', η, η')` of `λ_η ∘ I_w`
  (p. 75), and the linear relations satisfied by the coefficients of a functional
  `∑_η c(η) λ_η` that vanishes on the kernel of `I_{w₀}` (p. 76). §I.4, pp. 85–87:
  Theorem I.4.2, the value of the Whittaker functional `Λ(c)` on the translates of the spherical
  vector. §I.2: exceptional quasicharacters are dominant (p. 71); Proposition I.2.4 (p. 63, PDF
  p. 30), the image of the spherical vector under the intertwining operators.
- Kazhdan–Patterson, *Corrections to: Metaplectic forms*, p. 419: the assertion
  `⟨λ_{η_v}, v_{0,v}⟩ = 0` for `η_v ∉ H̃_{*,v}` used on p. 119 is false; the corrected
  relation between `c_S` and `c_{S ∪ {v}}`, the factor `T(S)` and the corrected formula of
  Theorem II.2.2.

## Notation

The data are those of `KPThetaWhittakerProperties`: the adelic cover given by `D` with the
rational lift `σ`, an exceptional quasicharacter `ω` of `H̃_{n,𝔸} Z̃_𝔸 = kpPowerCenterPreimage D c`,
the continued Eisenstein series `Eis` with a residue `θ`, local maximal commutative subgroups
`H v` with restricted product `H̃_{*,𝔸} = kpAdelicLocalProduct D H`, a quasicharacter `ω'` of
`H̃_{*,𝔸}` extending `ω` (the `ω_*` of the paper), a nontrivial continuous character `ψ` of `𝔸_K`
trivial on `K`, and a measure `μ` on `𝔸_K`. For a finite set `S` of places:

- `G̃_𝔸(S) = kpPlaceSetCover D S`, the elements with components in the lifted levels
  `D.liftedLevel v` outside `S`;
- `H̃_𝔸(S) = H̃_𝔸 ∩ G̃_𝔸(S)` and `H̃_{*,𝔸}(S) = H̃_{*,𝔸} ∩ G̃_𝔸(S)`, with
  `H̃_𝔸 = kpAdelicTorusPreimage D`;
- `Λ_S(η, f) = kpPlaceSetWhittakerIntegral … μ ψ G̃_𝔸(S) f η`, the Jacquet integral of `f` at
  `η` over the coordinates of `N(𝔸_K)` whose lift lies in `G̃_𝔸(S)`;
- `T(S) = kpWhittakerCorrection r S`, the product over the finite places `v ∈ S` of
  `T_v = (1 + q_v⁻¹)(1 + q_v⁻¹ + q_v⁻²) ⋯ (1 + q_v⁻¹ + ⋯ + q_v^{-(r-1)})`;
- `W(φ) = borelWhittakerCoefficient … ψ φ 1`, the Whittaker coefficient
  `∫_{N(K) \ N(𝔸_K)} φ(n) ψ̄(n) dn`; `W(θ f₀)` is the `λ_𝔸(θ(f₀))` of p. 118.

A function `f` on the adelic cover is a *pure tensor spherical outside `S`* when

- (a) there are functions `F v` on the local covers with `f(x) = ∏_v F v (x_v)` for the image `x`
  of every restricted family of local elements, and `F v = 1` on `D.liftedLevel v` for every
  place `v ∉ S`; and
- (b) `f(g y) = f(g)` for all `g` and all `y` in `D.liftedLevelAway S`, the image of the restricted
  families that are trivial at the places of `S` and lie in the lifted levels elsewhere (module
  `Langlands.Covering.KazhdanPatterson.AdelicLevelNeighborhoods`), that is, the lift of
  `∏_{v ∉ S} K_v^*`.

The space `V(S)` of p. 119 is the image of `(⊗_{v ∈ S} V(ω'_v)) ⊗ (⊗_{v ∉ S} v_{0,v})`, where
`v_{0,v}` is the `K_v^*`-invariant vector with `v_{0,v}(1) = 1`. For the large sets `S` of the
statements below, the nonzero pure tensors spherical outside `S` are the nonzero pure tensors of
`V(S)`, and these span `V(S)`. Here is why. Let `f ≠ 0` satisfy (a) and (b), let `v ∉ S`, and
choose `x` with `f(x) ≠ 0`. Outside a finite set of places the components of a restricted family
lie in the lifted levels, where the factors `F w` with `w ∉ S` are `1`. So the product is finite,
and the factors `F w (x_w)` with `w ≠ v` are nonzero. Translating on the right by the image of
the family with component `k ∈ D.liftedLevel v` at `v` and `1` elsewhere then gives
`F v (y k) = F v (y)` for every `y`. Hence `F v` is right `K_v^*`-invariant with `F v (1) = 1`.
Through the left law of `f`, `F v` is a vector of `V(ω'_v)` (when `D.localCocycle v` is viewed
as the local cover of §I). For `v` outside `S` the `K_v^*`-invariant vector of `V(ω'_v)` is unique
up to a scalar: p. 119 speaks of *the* `K_v^*`-invariant vector `v_{0,v}`, and p. 118 puts into
`S` the places where there is none. So `F v = v_{0,v}`. Conversely, a pure tensor of `V(S)`
satisfies (a) and (b).

Condition (a) alone does not suffice. Let `v ∉ S` and `η⁰ ∈ H̃_v \ H̃_{*,v}`, and let `f_{η⁰}` be the
vector constructed in the proof of Lemma I.3.1 (p. 75). It is supported on `B̃_* η⁰ L w₀` for a
small open compact subgroup `L`, so it vanishes on the lifted level. Hence the factor
`v_{0,v} + f_{η⁰}` is also `1` on `D.liftedLevel v`. The right side of the expansion below only
involves values of `f` on `G̃_𝔸(S)`, where the factor at `v` is evaluated on the lifted level, so
it cannot distinguish the two factors.

## Coefficient functions: `IsKPThetaWhittakerCoefficientAt`

On p. 119 Kazhdan and Patterson obtain a function `c_S` on `H̃_𝔸(S)` with
`c_S(η h) = (ω_* μ_𝔸)(η)⁻¹ c_S(h)` for `η ∈ H̃_{*,𝔸}(S)` and `h ∈ H̃_𝔸(S)`, where `ω_* μ_𝔸` is
`ω' δ_B^{1/2}`, such that
`λ_𝔸(θ(J(⊗ f_v))) = ∑_{η ∈ H̃_{*,𝔸}(S) \ H̃_𝔸(S)} c_S(η) ∏_{v ∈ S} ⟨λ_{η_v}, f_v⟩` for
`⊗ f_v ∈ V(S)`. `IsKPThetaWhittakerCoefficientAt … S c_S` says that `c_S` is such a function:

1. `c_S(η) = 0` for `η ∉ H̃_𝔸(S)`;
2. `c_S(h η) = (ω'(h) δ_B^{1/2}(h))⁻¹ c_S(η)` for `h ∈ H̃_{*,𝔸}(S)` and `η ∈ H̃_𝔸(S)`, with
   `δ_B^{1/2} = borelHalfModulus`, as in `KPThetaWhittakerProperties`;
3. for every `f₀ ∈ 𝓕₀(ω)` (`kpEisensteinSections`) and every `f ∈ 𝓕_*(ω')`
   (`borelInducedFunctions` for `ω'`) with `f₀(g) = ∑_{t ∈ H*_k / H*_{n,k} Z*_k} f(σ(t) g)` that
   is a pure tensor spherical outside `S` (conditions (a) and (b) above),

   `W(θ f₀) = ∑ᶠ_{η ∈ H̃_{*,𝔸}(S) \ H̃_𝔸(S)} c_S(η) Λ_S(η, f)`,

   where `η` runs over the representatives `Quotient.out` of the right cosets, exactly as in the
   sum of `KPThetaWhittakerProperties`.

The paper regards `c_S` as a function on `H̃_𝔸(S)`; condition 1 extends it by zero, and only its
values on `H̃_𝔸(S)` enter conditions 2 and 3. By condition 2 and the left transformation law of
`f` under `H̃_{*,𝔸}`, the product `c_S(η) Λ_S(η, f)` does not depend on the representative of the
coset. The sum `∑ᶠ` is a finite sum when the quotient is finite, as it is for the large sets `S`
of the statements below. The paper writes the product `∏_{v ∈ S} ⟨λ_{η_v}, f_v⟩` of local
Jacquet integrals where the Lean form has the global integral `Λ_S(η, f)`. For large `S`,
`η ∈ H̃_𝔸(S)` and `f` spherical outside `S`, the integrand of `Λ_S` at every place `v ∉ S` is `1`
on `N(𝒪_v)`, and the restriction of `μ` to `∏_{v ∈ S} K_v × ∏_{v ∉ S} 𝒪_v` is a Haar measure on
the first factor times the Haar probability measure on the second. So `Λ_S(η, f)` is the product
of the local Jacquet integrals at `v ∈ S` for local measures depending on `S` and `μ`; a change of
these measures multiplies `c_S` by a constant.

## The finite expansion: `KPThetaWhittakerExpansionProperties`

Under the hypotheses of `KPThetaWhittakerProperties` there is a finite set `S₀` of places such
that for every finite set `S ⊇ S₀` a coefficient function at `S` exists.

This is the assertion of p. 119 ("from § I.3 we see that there exists a function `c_S`"). On
p. 118 `S` contains the archimedean places, the places with `|n|_v < 1`, and the places at which
`V(ω'_v)` has no `K_v^*`-invariant vector. The Lean statement does not specify `S₀`: it asserts
that some finite set works. Besides the places of p. 118, it may contain the finitely many places
where `ψ` is ramified, where `H v` does not contain the lift of the integral diagonal torus (when
`S` contains them, the cosets of `H̃_{*,𝔸}(S)` in `H̃_𝔸(S)` correspond to the families of cosets
of `H̃_{*,v}` in `H̃_v`, `v ∈ S`, which are finite), and where the components of `σ(w₀)` are not
in the lifted levels.

The reason, following pp. 118–119: the composite
`⊗_{C[μ_n(k)]} V(ω'_v) → 𝓕₀(ω) → V_θ → ℂ` of `J`, `θ` and `λ_𝔸` is a Whittaker functional. On
`V(S)`, which is spanned by the pure tensors spherical outside `S` (see above), it is a Whittaker
functional on the finite tensor product of the `V(ω'_v)`, `v ∈ S`. An exceptional
quasicharacter is dominant (p. 71), so the Jacquet integrals `λ_{η_v}` converge (p. 74), and by
Lemma I.3.2 and the remark after it (p. 75) they span `Wh(V(ω'_v))` for
`η_v ∈ H̃_{*,v} \ H̃_v`. Hence the functional is a linear combination of the products
`∏_{v ∈ S} λ_{η_v}`, and its coefficients, arranged with `λ_{hη} = (ω' δ_B^{1/2})(h) λ_η` for
`h ∈ H̃_*` (p. 74), form a function `c_S` on `H̃_𝔸(S)` with the transformation law of
condition 2. Lemma I.3.2 is proved for a non-archimedean field (by Bernstein–Zelevinsky,
Theorem 5.2). At the archimedean places of `S` the argument of p. 119 tacitly uses the
archimedean analogue: the Whittaker functionals on `V(ω'_v)` are spanned by the Jacquet
integrals. §I.3 proves its lemmas only over a non-archimedean field.

## The compatibility in `S`: `KPThetaWhittakerCompatibilityProperties`

Under the hypotheses of `KPThetaWhittakerProperties` there is a finite set `S₀` of places such
that for finite sets `S₀ ⊆ S ⊆ S'`, every coefficient function `c_S` at `S` and every coefficient
function `c_{S'}` at `S'`,

`c_S(η) T(S) = c_{S'}(η) T(S')` for every `η ∈ H̃_𝔸(S)`.

For `S = S'` this says that the coefficient functions at `S` agree on `H̃_𝔸(S)`, since
`T(S) ≠ 0`. The statement does not assert that coefficient functions exist.

Origin. At the end of p. 119 Kazhdan and Patterson deduce from `⟨λ_1, v_{0,v}⟩ = 1` and
`⟨λ_{η_v}, v_{0,v}⟩ = 0` for `η_v ∉ H̃_{*,v}` that `c_S = c_{S'}` on `H̃_𝔸(S)` for large
`S ⊆ S'`, and define `c` on `H̃_𝔸` from the family `c_S`. The Corrections point out that the
second assertion is false and replace the argument: for `v ∉ S` with `|n|_v = 1` and `ω_{*,v}`
trivial on `H̃_{*,v} ∩ K_v^*`,

`∑_{η_v ∈ H̃_{*,v} \ H̃_v} c_{S ∪ {v}}(η × η_v) ⟨λ_{η_v}, v_{0,v}⟩ = c_S(η)`,

and by Theorem I.4.2 and Proposition I.2.4 the left side equals
`c_{S ∪ {v}}(η × 1) (1 − q_v⁻¹)(1 − q_v⁻²) ⋯ (1 − q_v^{-r}) / (1 − q_v⁻¹)^r`. This factor is the
local factor `T_v` of `T(S)`, since `(1 − q_v^{-(k+1)}) / (1 − q_v⁻¹) = 1 + q_v⁻¹ + ⋯ + q_v^{-k}`.
Hence `c_S(η) T(S) = c_{S ∪ {v}}(η) T(S ∪ {v})`, and the Corrections define
`c(η) = lim_S c_S(η) T(S)`.

Why the statement holds:

1. *Uniqueness on `H̃_𝔸(S)`.* By Lemma I.3.1 (p. 74), for every `η_v ∈ H̃_v` there is
   `f_{η_v} ∈ V(ω'_v)` with `λ_{η'_v}(f_{η_v}) ≠ 0` if `η'_v ∈ H̃_{*,v} η_v` and `= 0` otherwise.
   Testing the expansion at `S` on the pure tensors with components `f_{η_v}` at `v ∈ S` and
   spherical outside `S` isolates one coset at a time, so the expansion determines `c_S` on
   `H̃_𝔸(S)`. Lemma I.3.1 is proved for a non-archimedean field: `f_{η_v}` is supported on
   `B̃_* η_v L w₀` for a small open compact subgroup `L` (p. 75). At the archimedean places of `S`
   the paper tacitly uses the analogous separation, where a smooth bump function supported near
   `B̃_* η_v w₀` takes the place of `L`.
2. *One more place.* Let `v ∉ S`. Then `v ∉ S₀`, and `S₀` is taken so that `|n|_v = 1`, `ψ_v`
   has conductor `𝒪_v`, `ω'_v` is trivial on `H̃_{*,v} ∩ K_v^*` and `H v` contains
   `H̃_v ∩ K_v^*`. A pure tensor spherical outside `S` is spherical outside `S ∪ {v}`, since
   `D.liftedLevelAway (S ∪ {v}) ⊆ D.liftedLevelAway S`, so both expansions apply to it. At `v` the Jacquet integral `Λ_{S ∪ {v}}` splits off the local
   integral `λ_{η_v}(v_{0,v})`, for the Haar measure on `K_v` with `meas(𝒪_v) = 1` given by the
   decomposition of `μ` above; this is the normalization of Theorem I.4.2. By step 1 at `S`,
   `c_S(η)` is the sum of the Corrections.
3. *The relations `(*)`.* The functional `f ↦ W(θ(J f))` factors through the intertwining
   operator `I_{w₀}` at every place (p. 118). A combination `∑_η c(η) λ_η` that vanishes on the
   kernel of `I_{w₀}` satisfies `∑_η c(η) τ(^sω', s, η, η') = 0` for every simple reflection `s`
   (p. 76), so the coefficients satisfy the relations `(*)` of p. 119 at `v`:
   `∑_{η ∈ H̃_{*,v} \ H̃_v} c_{S ∪ {v}}(α(η × η')) τ(^sω'_v, s, η, η') = 0`. These are the
   hypotheses on `c` of Theorem I.4.2 (p. 85).
4. *The spherical computation.* Theorem I.4.2 at `h = 1` and Proposition I.2.4 evaluate the sum
   of step 2 as `T_v c_{S ∪ {v}}(η × 1)`. Since `η_v ∈ H̃_v ∩ K_v^* ⊆ H̃_{*,v}` and `ω'_v δ_B^{1/2}`
   is trivial there, `c_{S ∪ {v}}(η × 1) = c_{S ∪ {v}}(η)`. With `T(S ∪ {v}) = T(S) T_v` this gives
   `c_S(η) T(S) = c_{S ∪ {v}}(η) T(S ∪ {v})`.
5. *Induction.* Coefficient functions exist at the intermediate sets between `S` and `S'` by the
   finite expansion, and step 4 applied to the places of `S' \ S` one at a time, with step 1 at
   `S'`, gives the statement. Only the factors `T_v` of the places of `S' \ S`, which lie outside
   `S₀`, enter.

## The number field forms

`KPThetaWhittakerExpansionStatement` and `KPThetaWhittakerCompatibilityStatement` assert the two
properties on the number field cover of `KPThetaWhittakerStatement`, with the same quantifiers:
the cover `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` with parameter `c`,
its rational lift `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`, every injective `ε` of
`μ_n(K)` and every Haar measure `μ` on `𝔸_K` with `IsCovolumeOneAdeleHaar μ`. They instantiate
the general forms exactly as `KPThetaWhittakerStatement` instantiates `KPThetaWhittakerProperties`.

## Relation to the limit formula

The two forms are shaped so that, together, they give `KPThetaWhittakerStatement` by an argument
without further mathematics; this file does not prove it. Let `S₀` contain the sets of both
statements and choose a coefficient function `c_S` for each `S ⊇ S₀`. By the compatibility,
`c_S(η) T(S)` does not depend on `S ⊇ S₀` with `η ∈ G̃_𝔸(S)` (compare with `S ∪ S'`; off
`H̃_𝔸` both sides vanish). Put `C(η) = c_S(η) T(S)` for any such `S`, and `C(η) = 0` when `η`
lies in no `G̃_𝔸(S)`. Every element of `H̃_{*,𝔸}` lies in some `G̃_𝔸(S)`, so `C` has the
transformation law of `KPThetaWhittakerProperties`.
Let `f` be a pure tensor of `KPThetaWhittakerProperties`, whose local factors are `1` on the
lifted levels outside a finite set of places. Since `f` lies in `borelInducedFunctions`, it has
finite level. So it is right invariant under `D.liftedLevelAway S` for every `S` containing some
finite set (`exists_finset_forall_mem_liftedLevelAway_mul_eq_of_hasFiniteLevel` in
`Langlands.Covering.KazhdanPatterson.AdelicLevelNeighborhoods`). Let `S_f` be the union of these two
finite sets. Then `f` is spherical outside every `S ⊇ S₀ ∪ S_f`, and such an `S` gives
`T(S)⁻¹ ∑ C(η) Λ_S(η, f) = ∑ c_S(η) Λ_S(η, f) = W(θ f₀)`, using `T(S) ≠ 0`. The expression of the limit formula is therefore eventually constant along the finite
sets of places, equal to `W(θ f₀)`.

As in `KPThetaWhittakerStatement`, the relations `(*)` and the subspace `U⁰(ω)` of p. 119 are not
part of the statements of this file.

## Related statements

The local facts of §I.3 used above are stated, at a cover of `GL_{r+1}` over a non-archimedean
local field, in `KPWhittakerIntegralStatement`
(`Langlands.Covering.KazhdanPatterson.KPWhittakerIntegralStatement`): the Jacquet integrals, their
transformation under the maximal commutative subgroup, the separation of Lemma I.3.1 and the
spanning of the space of Whittaker functionals. `KPExceptionalGlobalKernelStatement`
(`Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelStatement`) states that
`θ(·, f₀) = 0` exactly when the normalized long intertwining operator `Ĩ_{w₀}` kills `f₀`, which
gives the factorization of `f₀ ↦ θ(·, f₀)` through the long intertwining operator used in the
relations `(*)`.
