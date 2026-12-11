# Part (b) of Theorem II.2.5 of Kazhdan and Patterson

The module `Langlands.Covering.KazhdanPatterson.KPThetaWhittakerCriteriaPartB` works with the
number field cover of `GL_{r+1}(𝔸_K)` of Kazhdan and Patterson, with adelic cocycle data
`D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` and a lift `σ` of the
rational points. It derives Theorem II.2.5 (`KPThetaWhittakerCriteriaProperties`) from three
global inputs:

* `KPThetaFiniteComponentProperties` (the finite components of the exceptional representation),
* `KPExceptionalResidueProperties` (the residues of the Eisenstein series),
* `KPThetaSemilocalWhittakerFactorizationProperties` (the factorization of the space `V_θ` of
  residues over a finite set `S` of finite places containing the places `v` with `|n|_v ≠ 1`,
  together with the factorization of its Whittaker coefficient).

The two main theorems are:

* `kpThetaWhittakerCriteriaProperties_of_semilocalFactorization hζ c hc ρ hJ s hs ε hε hOpen hπ
  σ hσ hcoeff hfin hres hfac`: if the kernel homomorphisms send the torus defects to the inverse
  Hilbert symbol (`hcoeff`), and `hfin`, `hres` and `hfac` are the three inputs above for `D`,
  `σ` and the injective character `ε` (`hres` with the standard proof that `a ^ n = 1` for
  `a ∈ μ_n(K)`), then `KPThetaWhittakerCriteriaProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ`
  holds: both part (a) and part (b).
* `kpThetaWhittakerCriteria_of_semilocalFactorization hfin hres hfac`: the statements
  `KPThetaFiniteComponentStatement`, `KPExceptionalResidueStatement` and
  `KPThetaSemilocalWhittakerFactorizationStatement` imply `KPThetaWhittakerCriteriaStatement`.
  The proof applies the previous theorem to the rational splitting
  `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`, the first two statements taken with Steinberg
  rank `r + 1`.

This module does not prove the three inputs; both theorems take them as hypotheses.

## Source and route

Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59, 1984, §II.2, pp. 122–127)
prove Theorem II.2.5. For part (b) (pp. 126–127) they take `S = {v : |n|_v < 1}`, factor
`V_θ = V_{0,S} ⊗ V^S`, and find `λ_S ∈ Wh(V_S)` such that the global Whittaker functional is
`λ_S(x') λ^S(y)` on `x' ⊗ y`. If `dim Wh(V_S) > 1`, they build from a functional orthogonal to
`λ_S` a proper subspace of `V_θ` stable under the adelic group, contradicting the irreducibility
of `V_θ`.

The proof here follows a different route after the factorization. It takes the factorization in
the form of `KPThetaSemilocalWhittakerFactorizationProperties`: for realizations `R w` of
`V₀(ω_w)` at the places `w ∈ S`, an injective linear map `Φ` from `(⊗_{w ∈ S} V(R w)) ⊗ M` onto
the span of the residues, intertwining the actions at the places of `S` with right translation,
and a linear form `L` on `⊗_{w ∈ S} V(R w)`, Whittaker at every place of `S`, such that the
Whittaker coefficient of `Φ (y ⊗ m)` at elements with trivial coordinates at `S` is
`L y * c' e m`. In place of the irreducibility argument it uses semilocal Kirillov uniqueness,
`kpSemilocalKirillovUniqueness` (module `KPSemilocalKirillovUniquenessProof`). It also uses the
vanishing of Whittaker forms on the kernel of the Whittaker coefficients over the mirabolic
preimages at `S`, `kpWhittakerFunctional_eq_zero_of_mem_kpPlacesWhittakerKernel` (module
`KPSemilocalWhittakerSpanning`). The steps, for a finite place `v₀` with `|n|_{v₀} ≠ 1` (at the
other places part (b) is its hypothesis) and a realization `R₀` of `V₀(ω_{v₀})`:

1. `S` is the set of finite places `w` with `|n|_w ≠ 1`, finite by
   `finite_setOf_adicAbv_natCast_ne_one`. Take `R v₀ = R₀`, and at the other places of `S` the
   irreducible realizations of `kpFinitePlaceIrreducibleRealization_of_exceptional` (module
   `KPFinitePlaceExceptionalRealization`), turned into realizations by
   `nonempty_kpFinitePlaceRealization_of_irreducible`. The character of `𝔸_K` is the standard one,
   `CuspidalWhittaker.adelicCharacter K`.
2. Part (a), `exists_borelWhittakerCoefficient_ne_zero_of_exceptional`, applies because its
   hypothesis at the places with `|n|_v = 1` follows from that of part (b)
   (`KPFinitePlaceWhittakerRankSatisfies.mono`). It gives a residue `θ f₀` whose Whittaker
   coefficient is not identically zero. The residues are continuous and left invariant under `σ`
   (from `KPExceptionalResidueProperties`), hence so is every `Φ x`.
3. Some `Φ (y ⊗ m)` has a nonzero Whittaker coefficient at an element with trivial coordinates at
   the places of `S` (`exists_borelWhittakerCoefficient_tmul_ne_zero`). Such elements and the images
   `j_w(p)` of the local covers at `w ∈ S` generate the adelic cover
   (`forall_of_placeCoordinate_mem`), and `Φ` turns right translation by `j_w(p)` into the action
   at `w`. Hence `L y ≠ 0` and `m ≠ 0`.
4. Every Whittaker functional `μ` for the action at a place of `S` vanishes on the semilocal
   Kirillov kernel of `L` (`kpWhittakerFunctional_eq_zero_of_mem_kpSemilocalMirabolicKernel`). For
   `t` in the kernel, the Whittaker coefficient of `Φ (t ⊗ m)` vanishes on the mirabolic preimages
   at `S`, because it is `L t * c' e m = 0` at elements with trivial coordinates at `S` and the
   kernel is stable under the mirabolic preimages. The vanishing theorem of
   `KPSemilocalWhittakerSpanning`, applied to the Whittaker form `x ⊗ m ↦ μ x * m' m` with
   `m' m ≠ 0`, then gives `μ t = 0`.
5. At `v₀` the Whittaker functionals form a line (`kpWhittakerFunctionals_eq_span_of_forall_kernel`,
   `rank_kpWhittakerFunctionals_eq_one_of_forall_kernel`). Take a pure tensor `⊗_w y_w` with
   `L (⊗_w y_w) ≠ 0` (`exists_tprod_apply_ne_zero`). For a Whittaker functional `μ` of `V(R v₀)`,
   `L` composed with the operator `x ↦ μ x • y_{v₀}` on the factor at `v₀` is Whittaker at every
   place of `S`. By step 4 and semilocal Kirillov uniqueness it is a multiple `d • L`, so `μ` is a
   multiple of `x ↦ L (⊗_w y'_w)`, where `y'` is `y` with the factor at `v₀` replaced by `x`
   (`eq_smul_of_comp_tensorFactorRankOne`). This form is a nonzero Whittaker functional.
6. The dimension does not depend on the nontrivial character of `K_{v₀}`
   (`rank_kpWhittakerFunctionals_eq_of_finitePlace`). Every such character is `x ↦ ψ₀(a x)` for a
   unit `a` and the component `ψ₀` at `v₀` of the standard character of `𝔸_K`, and scaling the
   character does not change the dimension (`rank_kpWhittakerFunctionals_scale`, module
   `KPWhittakerCharacterScaling`).

## Declarations

All declarations are in the namespace `Langlands.KazhdanPatterson`.

### Operators on one factor of a tensor product

For a finite family of complex vector spaces `Vⱼ` and `i`, the operator `map (mulSingle i A)` on
`⨂ⱼ Vⱼ` acts by `A` on the factor at `i`.

* `map_mulSingle_tprod`, `map_mulSingle_commute`, `map_mulSingle_smul_one`,
  `map_mulSingle_eq_smul_one`, `map_mulSingle_smul`: its value on pure tensors; operators on
  distinct factors commute; a scalar on one factor is that scalar on `⨂ⱼ Vⱼ`; scaling `A` scales
  the operator.
* `isSmooth_of_map_mulSingle`: a representation acting through a smooth representation on one
  factor is smooth.
* `tensorFactorRankOne i₀ μ y₀` (definition): the operator acting on the factor at `i₀` by
  `x ↦ μ x • y₀`, with `tensorFactorRankOne_tprod`, `tensorFactorRankOne_commute` and
  `tensorFactorRankOne_mul_self` (if `μ ∘ A = a • μ`, composing with `A` on the factor at `i₀`
  multiplies it by `a`).
* `eq_smul_of_comp_tensorFactorRankOne`: if `L ∘ tensorFactorRankOne i₀ μ (y i₀) = d • L` and
  `L (⊗ⱼ yⱼ) ≠ 0`, then `μ = (d / L (⊗ⱼ yⱼ)) • (x ↦ L (⊗ⱼ y'ⱼ))`.
* `exists_tprod_apply_ne_zero`, `comp_tprod_ne_zero`: a nonzero linear form on `⨂ⱼ Vⱼ` is nonzero
  at a pure tensor, and then `x ↦ L (⊗ⱼ y'ⱼ)` is nonzero.
* `comp_tensorFactorRankOne_apply_of_ne`, `comp_tensorFactorRankOne_apply_self`,
  `comp_tprod_apply`: transformation laws under operators on one factor carry over to these
  compositions.

### Generic lemmas

* `apply_eq_zero_of_mem_kpSemilocalMirabolicKernel`, `apply_mem_kpSemilocalMirabolicKernel`: a
  linear form vanishes on its semilocal Kirillov kernel, which is stable under the mirabolic
  preimages.
* `dualDistrib_firstFactor_apply`, `exists_dual_apply_ne_zero`: the form `v ⊗ m ↦ μ v * m' m` on
  `V ⊗ M` transforms like `μ` under `ρ g ⊗ 1`; a nonzero vector has a linear form nonzero on it.
* `rank_eq_one_of_eq_span_singleton`, `ne_zero_of_apply_ne_zero_of_map_smul`,
  `forall_mem_span_of_forall`: a line has rank `1`; a vector where a homogeneous function is
  nonzero is nonzero; a property stable under `0`, sums and scalar multiples passes to spans.

### Places

* `finite_setOf_adicAbv_natCast_ne_one hn`: for `n ≠ 0` the finite places `v` with `|n|_v ≠ 1`
  form a finite set (the prime ideals dividing `n`).
* `rank_kpWhittakerFunctionals_eq_of_finitePlace v D hn ψ₁ ψ₂ π`: over the completion of `K` at a
  finite place `v`, for any cover of `GL_{r+1}(K_v)` by the `n`-th roots of unity, the
  `ψ₁`- and `ψ₂`-Whittaker functionals of a representation have the same dimension.

### Coordinates of the adelic cover

* `placeCoordinate_kpFinitePlaceAdelicEmbedding_of_ne`,
  `exists_placeCoordinate_kpFinitePlaceAdelicEmbedding_eq`: the coordinates of `j_v(p)`.
* `mem_kpMirabolicPreimage_of_placeCoordinate`: `p` lies in the mirabolic preimage when the
  coordinate at `v` of `j_v(p)` is mirabolic.
* `forall_of_placeCoordinate_mem S H Q`: a property of elements of the adelic cover that holds
  at the elements with trivial coordinates at the places of `S` and is preserved by right
  multiplication by `j_v(p)` for `v ∈ S` and `p` such that the coordinate at `v` of `j_v(p)` lies
  in `H v` holds at every element whose coordinate at each `v ∈ S` lies in `H v`.

### Tensor products of realizations

For a finite set `S` of finite places and realizations `R w` (`KPFinitePlaceRealization`):

* `kpRealizationTensorRep_apply`, `isSmooth_kpRealizationTensorRep`, `kpRealizationTensorRep_inl`,
  `kpRealizationTensorRep_commute`: the action `kpRealizationTensorRep R v` of the local cover at
  `v` on `⊗_{w ∈ S} V(R w)` acts on the factor at `v`; it is smooth, genuine with the coefficient
  character, and commutes with the actions at the other places.
* `kpRealizationTensorRankOne R v₀ μ y₀`: `tensorFactorRankOne` on `⊗_{w ∈ S} V(R w)`.
* `comp_kpRealizationTensorRankOne_mem_of_ne`, `comp_kpRealizationTensorRankOne_mem_self`,
  `comp_kpRealizationTensorRankOne_mem`, `comp_tprod_mem_kpWhittakerFunctionals`: composing with
  `kpRealizationTensorRankOne` for a Whittaker functional `μ` of `V(R v₀)` keeps a form Whittaker
  at every place of `S`; `x ↦ L (⊗_w y'_w)` is a Whittaker functional of `V(R v₀)` when `L` is
  Whittaker at `v₀`.
* `exists_eq_smul_of_kpSemilocalMirabolicKernel`: `kpSemilocalKirillovUniqueness` on
  `⊗_{w ∈ S} V(R w)`.
* `kpWhittakerFunctionals_eq_span_of_forall_kernel`,
  `rank_kpWhittakerFunctionals_eq_one_of_forall_kernel`: step 5 above.

### The global argument

These take the cover data, a nontrivial continuous character `ψ` of `𝔸_K` trivial on `K`, and `Φ`
as above.

* `kpWhittakerFunctional_eq_zero_of_mem_kpSemilocalMirabolicKernel`: step 4 above.
* `borelWhittakerCoefficient_mul_kpFinitePlaceAdelicEmbedding`: the Whittaker coefficient of
  `Φ x` at `e * j_v(p)` is that of `Φ ((R_v(p) ⊗ 1) x)` at `e`.
* `exists_borelWhittakerCoefficient_tmul_ne_zero`: step 3 above.
* `rank_kpWhittakerFunctionals_eq_one_of_factorization`: from the factorization with
  `L ∈ Wh(ψ' w)` at every `w ∈ S` and a nonzero `W(Φ (y ⊗ m))(e)` with `e` trivial at `S`, the
  `ψ' v₀`-Whittaker functionals of `V(R v₀)` form a space of dimension `1`.
* `rank_kpWhittakerFunctionals_eq_one_of_range_eq_span`: the same in the form of
  `KPThetaSemilocalWhittakerFactorizationProperties`, with `Φ` onto the span of a set `T` of
  continuous `σ`-invariant functions one of which has a nonzero Whittaker coefficient, for every
  nontrivial character of `K_{v₀}` and every realization `X = R v₀`.

### Assembly

* `nonempty_kpFinitePlaceRealization_of_irreducible`: a `KPFinitePlaceIrreducibleRealization`
  gives a `KPFinitePlaceRealization`.
* `KPFinitePlaceWhittakerRankSatisfies.mono`: monotonicity in the predicate on dimensions.
* `kpThetaWhittakerCriteriaProperties_of_semilocalFactorization`,
  `kpThetaWhittakerCriteria_of_semilocalFactorization`: the main theorems.
