# Semilocal factorization of the Whittaker coefficient of the exceptional representation

`KPThetaSemilocalWhittakerFactorizationStatement` states the factorization of the global
Whittaker functional of the exceptional representation `V_θ` over a finite set `S` of finite
places. Kazhdan and Patterson use it in their proof of Theorem II.2.5 (b) (*Metaplectic forms*,
Publ. Math. IHÉS 59, 1984, §II.2, p. 126). There `S` is the set of places with `|n|_v < 1` and
`V_θ = V_{θ,S} ⊗ V^S`. If `λ^S` generates the space `Wh(V^S)` of Whittaker functionals on
`V^S`, there is `λ_S ∈ Wh(V_{θ,S})` with `λ(x' ⊗ y) = ⟨λ_S, x'⟩ ⟨λ^S, y⟩`. The statement is
asserted for the number field cover of `GL_{r+1}(𝔸_K)` built from the Hilbert symbol, with the
hypotheses of `KPThetaWhittakerCriteriaStatement`. The module states the result and does not
prove it.

## The definitions

Throughout, `D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` is the
adelic cocycle data, `ω` is a quasicharacter of `kpPowerCenterPreimage D c` and `ε` is an
injective character of `μ_n(K)`. For a finite place `v`, `σ_v` is the local cocycle
`WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ` and
`j_v = WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding` sends the local cover at `v` into the
adelic cover.

- `KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v` is a structure. Its fields are exactly the
  data over which `KPFinitePlaceWhittakerRankSatisfies` quantifies:
  - local splitting data `Dv` for `σ_v` whose topology makes
    `WeilHilbertSymbol.kpFinitePlaceCoverEquiv` a homeomorphism (`isHomeomorph`);
  - inducing data `P` for the faithful character `kpFinitePlaceCoefficientCharacter hζ v ε hε`
    (that is, `ε ∘ ι_v⁻¹`);
  - the condition `centralCharacter_eq`: `P` has central character `ω ∘ j_v` at the central
    elements that `j_v` sends to `kpPowerCenterPreimage D c`;
  - a lift `g` of the permutation matrix of `Fin.revPerm` (`hg`);
  - a Haar measure `μ` on the lifted radical intersection `kpIntertwiningSubgroup`
    (`isHaarMeasure`);
  - an intertwiner `I` from the principal series of `P` to that of `P.weylTwist hg`, given by the
    standard intertwining integral for `μ` (`hasIntegral`).

  The structure is declared without the automatically generated size and injectivity lemmas,
  which are expensive to elaborate for these dependent fields.
- `KPFinitePlaceRealization.space R` is the image `kpPrincipalSeriesIntertwinerImage` of the
  intertwiner of `R`. It is a genuine smooth representation of the local cover at `v` for the
  topology `R.Dv.topology`. This is the realization of `V₀(ω_v)` that
  `KPThetaFiniteComponentStatement` and `KPThetaWhittakerCriteriaStatement` use.
- `KPRealizationTensorSpace R`, for a finite set `S` of finite places and realizations `R w` at
  the places `w ∈ S`, is the tensor product `⨂[ℂ] w : S, (R w).space.obj`. It is a `def` with its
  own `AddCommGroup` and `Module ℂ` instances, so that the elaborator does not unfold the tensor
  product.
- `kpRealizationTensorRep R v`, for `v ∈ S`, is the representation of the local cover at `v` on
  `KPRealizationTensorSpace R` through the factor at `v`: `g` acts by `⊗_w T_w`, where `T_v` is
  the action of `g` on `(R v).space` and `T_w = 1` for `w ≠ v`. It is
  `PiTensorProduct.mapMonoidHom` composed with `MonoidHom.mulSingle`. The actions at distinct
  places commute.

## The statement

`KPThetaSemilocalWhittakerFactorizationProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ` has the
same leading hypotheses as `KPThetaWhittakerCriteriaProperties`. For every `ω` and exponent `l`
with `IsKPEisensteinCharacter`, `IsKPEisensteinExponent` and `IsKPAdelicExceptionalCharacter`,
completed `L`-functions `Λ i j` of the Hecke characters `χ i j` with `IsKPRootPowerHeckeCharacter`,
every family `Eis` that agrees with `kpEisensteinSeries` on the dominant cone and is meromorphic
on `U`, and every `θ` with `IsKPExceptionalResidue` for the space
`𝓕₀ = kpEisensteinSections D c σ hOpen hπ _ hσ ω`, it assumes the hypothesis of part (b) of the
theorem: `KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (· = 1)` at every finite
place `v` with `|n|_v = 1`.

It then asserts the following. Let

- `S` be a finite set of finite places containing every finite place `v` with `|n|_v ≠ 1`;
- `R v` be a realization (`KPFinitePlaceRealization`) at each `v ∈ S`;
- `ψ : AddChar (Adeles K) Circle` be continuous, trivial on `K` and nontrivial.

Then there are a complex vector space `M : Type u`, a linear map
`Φ : KPRealizationTensorSpace R ⊗[ℂ] M →ₗ[ℂ] (D.cocycle.Extension → ℂ)`, a linear form `L` on
`KPRealizationTensorSpace R` and a function `c' : D.cocycle.Extension → M → ℂ` such that

1. `Φ` is injective and its range is `V_θ`, the span of `θ '' 𝓕₀`;
2. `Φ` intertwines the local actions at the places of `S` with right translation: for `v ∈ S`
   and `g` in the local cover at `v`,
   `Φ ((kpRealizationTensorRep R v g ⊗ id) x) e = Φ x (e * j_v g)`;
3. for every `v ∈ S` there is a `ψv : UnitaryAdditiveCharacter K_v` (continuous and nontrivial)
   with `L ∈ kpWhittakerFunctionals σ_v (R v).Dv _ ψv (kpRealizationTensorRep R v)`;
4. for every `e` in the adelic cover whose coordinates `D.placeCoordinate (.inl v) e` at the places
   `v ∈ S` are `1`, and all `y` and `m`,
   `borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ _ hσ) ψ (Φ (y ⊗ₜ m)) e
   = L y * c' e m`.

The Whittaker coefficient in 4 is the one of `KPThetaWhittakerCriteriaProperties`, for the
adelic topology `D.adelicTopology`. The content of 4 is that `c' e m` does not depend on `y`: on
the vectors `Φ (y ⊗ₜ m)`, at the elements `e` trivial at `S`, the Whittaker coefficient is a
multiple of `L y`.

`KPThetaSemilocalWhittakerFactorizationStatement` asserts these properties for every number field
`K` containing the `n`-th roots of unity, every `r`, `c`, kernel homomorphisms `ρ` sending the
torus defects to the inverse Hilbert symbol (`hcoeff`), every `hTor`, all local topologies with
`hOpen` and `hπ`, and every injective `ε`, with the rational splitting
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` as `σ`. These are the quantifiers of
`KPThetaWhittakerCriteriaStatement`.

## Why the statement holds

The argument is the one of Kazhdan and Patterson on p. 126, with their Theorem II.2.1.

1. **The local components.** By Theorem II.2.1, `V_θ` is the restricted tensor product over
   `ℂ[μ_n(K)]` of the local components `V₀(ω_v)` over all places `v`. Under `hcoeff`, the condition
   `centralCharacter_eq` fixes the central character of `P` on the whole centre of the covered
   torus (see the discussion of this condition in `KPThetaFiniteComponentStatement.md`). So the
   image of the intertwiner of any realization `R v` is isomorphic to `V₀(ω_v)`. The coefficients
   `μ_n` act on each factor through the same character, so the tensor product over `ℂ[μ_n(K)]` is
   the tensor product over `ℂ`.
2. **The decomposition.** Grouping the places of `S` gives `V_θ ≅ (⊗_{v ∈ S} V(R v)) ⊗ V^S`. Here
   `V^S` is the restricted tensor product of the factors at the places outside `S`, archimedean
   places included. Take `M = V^S` and `Φ` this isomorphism, composed with the inclusion of
   `V_θ` into the functions on the adelic cover. Then 1 and 2 hold.
3. **Uniqueness outside `S`.** At a finite place outside `S` the factor has a one-dimensional
   space of Whittaker functionals, by hypothesis. At an archimedean place the space of continuous
   Whittaker functionals is one-dimensional. Kazhdan and Patterson deduce this from the
   hypotheses and their Theorems I.3.5 and I.6.5 (p. 123). So `Wh(V^S)` is one-dimensional,
   spanned by some `λ^S`.
4. **Factorization.** The global functional `λ(φ) = W(φ)(1)` lies in `Wh(V_θ)`, and by 3 it has
   the form `λ_S ⊗ λ^S` with `λ_S` a Whittaker functional on `⊗_{v ∈ S} V(R v)` for the local
   components `ψ_v`, `v ∈ S`. Kazhdan and Patterson derive this from the Fourier expansion of
   Theorem 1 of their reference [40]. Each `ψ_v` is nontrivial: `K + K_v` is dense in `𝔸_K`, so a
   character of `𝔸_K / K` that is trivial on `K_v` is trivial. This gives 3 with `L = λ_S`.
5. **The values.** For `e` trivial at `S`, right translation by `e` acts on the factor `V^S`
   only, through an operator `ρ^S(e)`. So `W(Φ (y ⊗ m))(e) = λ(ρ(e) Φ (y ⊗ m)) = λ_S(y) λ^S(ρ^S(e) m)`.
   This gives 4 with `c' e m = λ^S(ρ^S(e) m)`.

## Relation to the source

- **The set `S`.** In the source, `S` is exactly the set of places with `|n|_v < 1`. These are
  finite places, since `|n|_v ≥ 1` at the archimedean places. Here `S` is any finite set of finite
  places that contains them. The argument is unchanged when some places with `|n|_v = 1` are
  moved into `S`.
- **The local characters.** In the source, `λ_S` is a Whittaker functional for the local
  components of the global character. The Library has no definition of the local components of a
  character of `𝔸_K`, so 3 asserts only that some nontrivial character `ψv` of `K_v` works at
  each `v ∈ S`. This is weaker than the source. It still allows applying the Kirillov uniqueness
  of `KPSemilocalKirillovUniquenessStatement` to `L`, since that statement fixes no particular
  character.
- **The factor `V^S`.** The statement does not give `M` an action of the cover outside `S`. It
  records only the values of the Whittaker coefficient at the elements trivial at `S`, through
  `c'`. These are what the proof of Theorem II.2.5 (b) uses: there the vanishing of `λ_S` on a
  subspace `U_S` gives the vanishing of `θ(U(u))` on `U_S ⊗ V^S`.
- **The realizations.** The local components at the places of `S` are given by the same data as
  in `KPFinitePlaceWhittakerRankSatisfies`, so that the statement can be combined with the
  hypotheses and conclusions of `KPThetaWhittakerCriteriaStatement` without a comparison of
  realizations.

## Checks

- **`n = 1`.** Every finite place has `|n|_v = 1`, so `S` may be empty. Then the tensor product is
  `ℂ`, clause 3 is vacuous, and the conclusion holds with `M = V_θ`, `Φ` the canonical isomorphism,
  `L` the identity of `ℂ` and `c' e m = W(m)(e)`.
- **`V_θ = 0`.** Take `M = 0`. Then `Φ = 0` is injective with range `0`, and 4 holds with `c' = 0`.
- **Nontriviality of `ψv`.** The structure `UnitaryAdditiveCharacter` requires a nontrivial
  character. For the trivial character, a "Whittaker functional" would only be invariant under
  the lifted unipotent subgroup, and clause 3 would not identify `L` with a Whittaker functional
  at the places of `S`.
