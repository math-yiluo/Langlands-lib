# Uniform analytic properties of the continued Kazhdan–Patterson Eisenstein series

The module `Langlands.Covering.KazhdanPatterson.KPEisensteinUniformHolomorphyStatement` states the
analytic properties of the continued Eisenstein series `E(g, ω|·|^ν, f_ν)` of Kazhdan and Patterson
(*Metaplectic forms*, §II.1) locally uniformly in the group variable `g`. The statement is the
`Prop`-valued definition `Langlands.KazhdanPatterson.KPEisensteinUniformHolomorphyStatement`. This
file does not prove it.

## Why a uniform statement

`KPEisensteinHolomorphyStatement` and `KPExceptionalResidueStatement` describe the continued series
one group element at a time: for every `g`, the function `ν ↦ Eis ν f g` is meromorphic, its
normalization by L-functions is holomorphic near the points of the closed positive chamber off the
hyperplanes `T_α`, and its normalized limit at an exceptional point is `θ f g`. The neighbourhoods
and the bounds there may depend on `g`. An integral of the series over a compact set of the cover,
such as the Whittaker coefficient `∫_{N(K) \ N(𝔸_K)} E(n, ω, f) ψ̄(n) dn` of §II.2, needs bounds
that hold for all `g` in the compact set at once. Pointwise holomorphy in `ν` alone does not give
such bounds.

Kazhdan and Patterson work with this uniformity throughout. On p. 109 they describe the
continuation as a meromorphic function on `U × 𝓕₀(U)` *with values in the space of slowly
increasing functions on `G_k \ G_𝔸`*. Their sections are right smooth and of finite level.
For reductive groups and K-finite inducing data, Bernstein and Lapid prove meromorphic
continuation and give its Fréchet formulation in spaces of functions of uniform moderate
growth (Theorem 2.3 and the corollary at the end of §8.6). The corresponding formulation
for all right-smooth finite-level sections of the cover is
`KPCoverSmoothEisensteinMeromorphicContinuation` in
`Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance`. The present statement
records the consequences of that formulation that integrals over compact sets use,
for every function `Eis` with the defining properties of the continued series.

## Uniform holomorphy near a point

`IsLocallyUniformHolomorphicAt Φ Dom ν₀`, for `Φ : (Fin r → ℂ) → E → ℂ` and a topological space
`E`, says: there are a neighbourhood `W` of `ν₀` and a function `H ν g` such that

- `ν ↦ H ν g` is complex differentiable on `W` for every `g`;
- for every compact `C ⊆ E` there is `M` with `‖H ν g‖ ≤ M` for all `ν ∈ W` and `g ∈ C`;
- `Φ ν g = H ν g` for all `ν ∈ W ∩ Dom` and all `g`.

The extension is holomorphic in `ν` on the interior of `W` and bounded on `W × C` for
each compact `C ⊆ E`. For dense `Dom`, agreement on `Dom ∩ interior W` and continuity
in `ν` determine `H` on the interior of `W`, hence determine its germ at `ν₀`.

## The statement

`KPEisensteinUniformHolomorphyProperties D c hOpen hπ hA σ hσ ε` takes the data of
`KPEisensteinHolomorphyProperties`, on the cover given by restricted-product cocycle data `D` with
coefficients killed by `n`, the lift `σ` of `GL_r(K)` and the adelic topology `D.adelicTopology`:

- a quasicharacter `ω` of `kpPowerCenterPreimage D c` extending `ε`
  (`IsKPEisensteinCharacter`), with real exponent `l` (`IsKPEisensteinExponent`);
- Hecke characters `χ i j` with `IsKPRootPowerHeckeCharacter D c ω i j (χ i j)` for `i < j` and
  completed L-functions `Λ i j` (`HeckeCharacter.IsCompletedLFunction`);
- a function `Eis ν f g` equal to `kpEisensteinSeries D σ (F ν)` for the flat family `F` through
  `f ∈ 𝓕₀(ω)` where `l + Re ν` is dominant (`IsKPEisensteinDominant`), with `ν ↦ Eis ν f g`
  meromorphic with domain of holomorphy the open dense set `U` for every `f` and `g`.

Here `𝓕₀(ω) = kpEisensteinSections D c σ hOpen hπ hA hσ ω`. For every `f ∈ 𝓕₀(ω)` it asserts:

1. **Automorphy.** For `ν ∈ U`, `Eis ν f` is continuous and `Eis ν f (σ γ * g) = Eis ν f g` for
   every `γ ∈ GL_r(K)`.
2. **Holomorphy on `U`.** For `ν₀ ∈ U`, `Eis · f` is locally uniformly holomorphic at `ν₀` on `U`.
3. **Meromorphy.** For every `ν₀` there is `d`, analytic at `ν₀` and not identically zero near
   `ν₀`, such that `ν ↦ d(ν) · Eis ν f` is locally uniformly holomorphic at `ν₀` on `U`.
4. **The normalized series.** Let `ν₀` satisfy `l_j + Re ν₀_j ≤ l_i + Re ν₀_i` for `i < j` (the
   closed positive chamber `Ω₊`) and `χ i j ‖·‖^{n(ν₀_i - ν₀_j)} ≠ ‖·‖` as functions on the ideles
   for `i < j` (off the hyperplanes `T_α`). Then `∏_{i<j} Λ i j (1 + n(ν_i - ν_j)) · Eis ν f` is
   locally uniformly holomorphic at `ν₀`, at the points of `U` where every `Λ i j` is analytic at
   `1 + n(ν_i - ν_j)`.
5. **The residue.** If `ω` is exceptional (`IsKPAdelicExceptionalCharacter`) and `θ` is a residue
   of `Eis` at `0` on `𝓕₀(ω)` (`IsKPExceptionalResidue`), then
   `(∏_{i<j} Λ i j (n(ν_i - ν_j)))⁻¹ · Eis ν f` is locally uniformly holomorphic at `0`, at the
   points of `U` where every `Λ i j` is analytic at `n(ν_i - ν_j)`.

`KPEisensteinUniformHolomorphyStatement` asserts these properties for the cover
`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData` built from the Hilbert symbol of Kazhdan and
Patterson, with parameter `c` and its rational splitting
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`, for every injective character `ε` of `μ_n(K)`.
The binders and the hypotheses on the local Steinberg data are those of
`KPEisensteinHolomorphyStatement`.

## Reading of the statement

- **The data.** The normalization of the L-functions, the root characters, the chamber `Ω₊`, the
  hyperplanes `T_α` and the quantification over all `Eis` and `U` with the defining properties are
  those of `KPEisensteinHolomorphyStatement` and `KPExceptionalResidueStatement`; their pages give
  the comparison with Kazhdan and Patterson. Items 4 and 5 are the uniform forms of the last
  assertion of Theorem II.1.3 and of the existence of the residue `θ` (p. 113). Item 5 assumes a
  residue `θ` instead of asserting one.
- **Where the identities hold.** `Eis` is fixed only on `U`, and `Λ i j` only away from a discrete
  set. The identities are therefore asserted at the points of `U`, respectively of `U` where the
  normalizing factors are analytic. Density gives uniqueness of the extension germs.
- **Analytic origin.** At regular parameters the all-smooth cover formulation gives
  continuous functions invariant under the rational lift, as in item 1. Its Fréchet
  formulation yields the compact bounds in items 2 and 3. The division argument for
  items 4 and 5 uses the common local denominator and the pointwise bounds from
  normalization or the residue limit. Cauchy's formula on circles that avoid the
  denominator's zeros gives holomorphic quotients with bounds uniform on compact sets
  of group elements.

## Sources

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed
page − 33.

- §II.1, printed p. 109 (PDF p. 76): the Eisenstein series, and their continuation as meromorphic
  functions on `U × 𝓕₀(U)` with values in the slowly increasing functions on `G_k \ G_𝔸`.
- §II.1, printed pp. 110–112 (PDF pp. 77–79): the root characters, the normalized series and the
  proof of Theorem II.1.3.
- §II.1, printed p. 111 (PDF p. 78): `Ω₊`, the hyperplanes `T_α`, Theorem II.1.3.
- §II.1, printed p. 113 (PDF p. 80): exceptional `ω` and the residue `θ`.

J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer. Math.
Soc. 37 (2024), 187–234. Source `bernstein-lapid-2024-meromorphic-continuation-eisenstein`.
See p. 189 for the K-finite scope, Theorem 2.3 (p. 191) for meromorphic continuation on
reductive groups, and the corollary at the end of §8.6 (p. 226) for its Fréchet form in
spaces of uniform moderate growth.
