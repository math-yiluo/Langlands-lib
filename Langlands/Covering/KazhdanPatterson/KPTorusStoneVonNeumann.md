# An abstract Stone–von Neumann comparison for torus covers

The module `Langlands.Covering.KazhdanPatterson.KPTorusStoneVonNeumann` proves an abstract form of
the Stone–von Neumann comparison of Kazhdan and Patterson (*Metaplectic forms*, 1984, §0.3,
pp. 53–56, applied in §II.1, pp. 107–109) for the induced representations defined in
`Langlands.Covering.KazhdanPatterson.KPAdelicTorusInduction`. All declarations are in the namespace
`Langlands.KazhdanPatterson`; those about a datum `d` are in
`Langlands.KazhdanPatterson.IsKPTorusStoneVonNeumannDatum`.

The module states its hypotheses as a structure on abstract subgroups of a topological group and
does not verify them for the cover of Kazhdan and Patterson.

## Setting

`E` is a group with a topology (a topological group where continuity is used),
`p : E →* AdelicGL K r` a homomorphism to `GL_r` of the adeles of a number field `K`, and
`T S H P Z : Subgroup E`. For a subgroup `M ≤ T` and a character `χ : M →* ℂˣ`,
`kpTorusInducedFunctions p T M hM χ` is the space of continuous functions `f : T → ℂ` of finite
level (right invariant under the elements near `1` with trivial archimedean component
`AdelicGL.infinite K r (p ·) = 1`) with `f(m x) = χ(m) f(x)` for `m ∈ M`, and
`kpTorusInducedRepresentation p T M hM χ` is the representation of `T` on it by right
translation. For `f` transforming under `S` by `χ₀`, `kpTorusAverage T H S hH χ' μ f` is the
function `x ↦ ∫_{H/(S∩H)} χ'(h_q)⁻¹ f(h_q x) dμ(q)`, where `h_q ∈ H` is a chosen representative
of `q`; its integrand is `kpTorusAverageIntegrand`.

## The hypotheses

`IsKPTorusStoneVonNeumannDatum p T S H P Z χ₀ χ'` (a `Prop`-valued structure) collects the
following hypotheses, for characters `χ₀ : S →* ℂˣ` and `χ' : H →* ℂˣ`:

- `S_le`, `H_le`: `S ≤ T` and `H ≤ T`;
- `H_comm`, `H_max`, `S_comm`, `S_max`: `S` and `H` are commutative, and an element of `T`
  commuting with all of `H` (resp. `S`) lies in `H` (resp. `S`); that is, `S` and `H` are maximal
  commutative subgroups of `T`;
- `Z_le_S`, `Z_le_H`, `Z_finite`, `Z_central`, `commutator_mem`: `Z` is a finite subgroup of
  `S ∩ H`, central in `T`, containing every commutator `⁅x, y⁆` of elements of `T`;
- `P_le_S`, `P_le_H`, `P_central`: `P` is a subgroup of `S ∩ H` central in `T`;
- `agree`: `χ₀` and `χ'` agree on `S ∩ H`;
- `eq_one_of_mem_Z`: `χ'` is injective on `Z`;
- `continuous_χ'`: `χ'` is continuous (for the subspace topology on `H`);
- `isOpen_H`: `H` is open in `T`;
- `small` (small subgroups): every neighbourhood `U` of `1` in `T` contains a subgroup `L` of
  elements with trivial archimedean component, such that for some neighbourhood `N` of `1` every
  `y ∈ N` with trivial archimedean component lies in `L`, and every `y ∈ N` is a product `a l`
  with `a ∈ P` and `l ∈ L`;
- `support` (finiteness of supports): for every neighbourhood `U` of `1` in `T` there is a finite
  set `F ⊆ T` such that every element of `T` commuting with the elements of `U ∩ H` with trivial
  archimedean component lies in `H y` for some `y ∈ F`.

The hypotheses are modelled on the situation of Kazhdan and Patterson, where `T` is the preimage
`H̃_𝔸` of the adelic diagonal torus, `S = H*_k H̃_{n,𝔸} Z̃_𝔸`, `H = H̃_{*,𝔸}`,
`P = H̃_{n,𝔸} Z̃_𝔸` and `Z` is the image of the coefficient group of the cover.

Two auxiliary functions on `T` are defined:

- `kpTorusDelta χ'`: equal to `χ'` on `H` and to `0` off `H`;
- `kpTorusSHFunction χ₀ χ'`: equal to `χ₀(s) χ'(m)` at `s m` (`s ∈ S`, `m ∈ H`) and to `0` off
  `S H`; it is well defined when `χ₀` and `χ'` agree on `S ∩ H` (`sh_value_eq`, `sh_apply`).

## Main result

`IsKPTorusStoneVonNeumannDatum.stoneVonNeumann`: let `d` be a datum, let `H ⧸ S.subgroupOf H`
(the group `H / (S ∩ H)`) carry a measurable structure making it a Borel space and be compact,
and let `μ` be a probability measure on it invariant under `H`. Then

1. for every `f` induced from `χ₀` and every `x ∈ T`, the integrand
   `kpTorusAverageIntegrand T H S d.H_le χ' f x` is `μ`-integrable;
2. there is a `ℂ`-linear isomorphism `e` from the functions induced from `χ₀` onto the functions
   induced from `χ'` whose underlying function is `f ↦ kpTorusAverage T H S d.H_le χ' μ f`,
3. `e` commutes with the right translations by `T`, and
4. both `kpTorusInducedRepresentation p T S d.S_le χ₀` and
   `kpTorusInducedRepresentation p T H d.H_le χ'` are irreducible
   (`Representation.IsIrreducible`).

The conclusion has the shape of the global comparison stated in
`Langlands.Covering.KazhdanPatterson.KPAdelicStoneVonNeumannStatement`.

Further results:

- `exists_invariant_probabilityMeasure`: if `H / (S ∩ H)` is compact (and a Borel space), the
  Haar measure normalized on the whole space is an `H`-invariant probability measure.
- `average_eq_sum`: for `f` induced from `χ₀`, `x ∈ T` and an `H`-invariant probability measure,
  the average at `x` is the finite average
  `[H : H_x]⁻¹ ∑_{c ∈ H/H_x} χ'(c)⁻¹ f(c x)` over representatives of `H` modulo the open
  subgroup `H_x = integrandStabilizer f x` of finite index (`isOpen_integrandStabilizer`,
  `finite_quotient_integrandStabilizer`), the subgroup of `H` under whose left translations the
  integrand at `x` is invariant.
- `average_eq_average`: in particular the average does not depend on the invariant probability
  measure.
- `isIrreducible_H`: the representation on the functions induced from `χ'` is irreducible
  (without compactness of `H / (S ∩ H)`).
- `exists_finset_of_rightInvariant`: for a neighbourhood `U` of `1` in `T` there are finitely many
  `y₁, …, y_k ∈ T` such that every function on `T` transforming on the left under `H` by `χ'` and
  right invariant under the elements of `U` with trivial archimedean component vanishes outside
  the cosets `H y_j`; `exists_finset_support` is the case of a function of finite level.
- `continuous_of_hasFiniteLevel`: a function of finite level transforming on the left under `P` by
  `χ'` is continuous.

General lemmas, independent of the datum:

- `integral_eq_sum_of_smul_invariant`: for a commutative group `G`, a subgroup `N` and a
  probability measure on `G / N` invariant under `G`, the integral of an integrable function
  invariant under a subgroup `G₁` of finite index is the average of its values at representatives
  of `G / G₁`.
- `finite_quotient_of_isOpen`: an open subgroup containing `N` has finite index in `G` when `G / N`
  is compact.
- `eq_zero_of_forall_integral_mul_eq_zero`: a finite Fourier argument (stated in the next
  section).
- `isIrreducible_of_linearEquiv`: a representation isomorphic, compatibly with the actions, to an
  irreducible one is irreducible.
- `complex_eq_one_of_forall_norm_pow_sub_one_le`: a complex number all of whose powers lie within
  distance `ε < 1` of `1` equals `1`.
- `mul_eq_commutatorElement_mul`, `commutatorElement_mul_left_of_commute`,
  `commutatorElement_mul_right_of_commute`, `commutatorElement_inv_left_of_commute`: commutator
  identities when the relevant commutators are central.

## The proof

The commutator character `beta x m = χ'(⁅x, m⁆)` (`x ∈ T`, `m ∈ H`) governs everything. Since
commutators lie in the central subgroup `Z`, it is multiplicative in each variable, depends on `x`
only modulo `H` (`beta_eq_of_mk_eq`), and since `χ'` is injective on `Z`, `beta x m = 1` exactly
when `x` and `m` commute (`commute_of_beta_eq_one`). A function `φ` transforming on the left under
`H` by `χ'` satisfies `φ(x m) = β(x, m) χ'(m) φ(x)` for `m ∈ H` (`apply_mul_mem_H`).

**Irreducibility of the functions induced from `χ'`** (`isIrreducible_H`). The function
`δ = kpTorusDelta χ'` is induced from `χ'` (`delta_mem`): it is continuous because `H` is open
(`continuous_delta`), and of finite level because, near `1`, elements with trivial archimedean
component lie in a small subgroup `L` contained in `H` on which `χ'` is trivial (`small_ker`, from
`small`, `isOpen_H` and the continuity of `χ'`; `χ'` has no small subgroups by
`complex_eq_one_of_forall_norm_pow_sub_one_le`). Every induced function is supported on finitely
many cosets `H y` (`exists_finset_support`, from `support`: on its support `φ(x u) = φ(x)` forces
`β(x, u) χ'(u) = 1` for small `u`, so `x x₀⁻¹` commutes with these `u`). If a subrepresentation
`W` contains `g ≠ 0`, translate so that `g(1) ≠ 0`. For each coset `H y` in the support with
`y ∉ H`, maximality of `H` gives `m ∈ H` with `β(y, m) ≠ 1` (`exists_beta_ne_one`), and
`(R_m g − β(y, m) χ'(m) g) / (χ'(m) (1 − β(y, m)))` lies in `W`, kills the coset `H y` and keeps
`g` on `H`, since its value at `x` is `(β(x, m) − β(y, m)) / (1 − β(y, m))` times `g(x)`
(`exists_mem_subrepresentation_eq_zero`). After finitely many steps this gives `g' ∈ W` equal to
`g` on `H` and vanishing off `H`, that is `g' = g(1) δ`, so `δ ∈ W`
(`deltaInduced_mem_of_ne_zero`). Finally every induced function `φ` is the finite combination
`∑ φ(y_j) R_{y_j⁻¹} δ` over representatives `y_j` of the cosets in its support, so `W` is
everything (`eq_top_of_deltaInduced_mem`).

**The average is well defined.** For `f` induced from `χ₀`, the integrand `h ↦ χ'(h)⁻¹ f(h x)`
on `H / (S ∩ H)` is locally constant (`isLocallyConstant_integrand`). Indeed, the commutator
character `m ↦ β(x, m)` is locally constant because `χ'` is continuous and takes finitely many
values on `Z` (`isLocallyConstant_beta`), so elements `v ∈ H` near `1` commute with `x`; and a
function of finite level transforming on the left under `P` by `χ'` satisfies
`f(y v) = χ'(v) f(y)` for `v` near `1` (`exists_nhds_apply_mul`, from `small`). Hence
`χ'(h v)⁻¹ f(h v x) = χ'(h v)⁻¹ f(h x v) = χ'(h)⁻¹ f(h x)` (`eventually_integrand_mul`). So the
stabilizer `H_x` of the integrand is an open
subgroup of `H` containing `S ∩ H`, of finite index when `H / (S ∩ H)` is compact, and the integral
is the finite average of `average_eq_sum` (`integral_eq_sum_of_smul_invariant`). In particular it
is integrable (`integrable_integrand`, via continuity on a compact space), and the average
transforms on the left under `H` by `χ'` (`average_mul_left`), is of finite level
(`average_hasFiniteLevel`) and is continuous, so it is induced from `χ'` (`average_mem`). This
gives the linear map `averageMap`, which commutes with right translations (`averageMap_comm`).

**Injectivity** (`averageMap_injective`). For `s ∈ S`, the integrand at `s x` equals
`χ₀(s) γ_s(q)` times the integrand at `x` (`integrand_mul_S`), where
`gamma s q = χ'(⁅h, s⁆)` for a representative `h` of `q`. The functions `γ_s` form a monoid of
locally constant functions with values in the `|Z|`-th roots of unity (`gamma_mul`,
`gamma_pow`, `isLocallyConstant_gamma`), and by maximality of `S` the only coset on which all of
them are trivial is the trivial one (`eq_one_of_forall_gamma_eq_one`). If the average of `f`
vanishes, then `∫ γ_s G dμ = 0` for the integrand `G` at `x₀` and all `s ∈ S`. The Fourier lemma
`eq_zero_of_forall_integral_mul_eq_zero` then gives `G(1) = f(x₀) = 0`: by compactness of the
complement of the open level set `{G = G(1)}`, finitely many `γ_{s_1}, …, γ_{s_k}` have a common
kernel `Q₃` (an open set containing the trivial coset) on which `G = G(1)`. With `N = |Z|`, the
product `∏_i (1 + γ_{s_i} + ⋯ + γ_{s_i}^{N−1})` equals `N^k` times the indicator of `Q₃`;
expanding it as a sum of elements of the monoid generated by the `γ_{s_i}` shows that its integral
against `G` vanishes, while it equals `N^k μ(Q₃) G(1)`. The invariant measure charges every
nonempty open set (`measure_ne_zero_of_isOpen`), since finitely many translates of such a set
cover the compact quotient, so `G(1) = 0`.

**Surjectivity and irreducibility of the functions induced from `χ₀`.** The function
`kpTorusSHFunction χ₀ χ'` is induced from `χ₀` (`sh_mem`) and is nonzero (`sh_one`), so by
injectivity the range of `averageMap` is a nonzero subrepresentation of the irreducible
representation on the functions induced from `χ'`; it is therefore everything. The bijective map
is the linear isomorphism `e`, and the irreducibility of the representation on the functions
induced from `χ₀` follows from `isIrreducible_of_linearEquiv`.

The proof constructs no inverse of the average and no direct irreducibility argument on the side
of `χ₀`: irreducibility there is transported through `e`.

## Source

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  §0.3 (pp. 53–56: Stone–von Neumann theorem for the torus cover) and §II.1 (pp. 107–109:
  application to `H*_k H̃_{n,𝔸} Z̃_𝔸` and `H̃_{*,𝔸}`). Registered source
  `kazhdan-patterson-1984-metaplectic-forms`.
