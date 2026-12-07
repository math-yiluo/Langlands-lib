# The real points of a similitude group as a linear real reductive group

Module `Langlands.Representation.RealReductive.Instances.Similitude`, namespace
`Langlands.RealReductive`. For a `ℚ`-algebra `A` finite over `ℚ`, an involution
`σ : Langlands.Shimura.AlgebraInvolution ℚ A` and a positive complex homomorphism
`h : Langlands.Shimura.AlgebraInvolution.PositiveComplexHom (σ.baseChange ℝ)`, the module
defines

```
similitudeReal σ h : RealReductiveGroup (SimilitudeAmbient A) (σ.Points ℝ)
```

an instance of the structure `RealReductiveGroup` of
`Langlands.Representation.RealReductive.Basic`, and its specialization
`harrisSimilitude D C` to Harris's unitary data. It also proves formulas for the involution,
the embedding, the hull, the Cartan involution and the fixed subgroup `K` of the Cartan
involution. It asserts no other property of these groups; in particular it does not assert
that they are of inner type, that their real points are connected in the Zariski topology,
or that `K` is compact or maximal.

## Sources

Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), §1, printed pp. 654–655 (source
`kottwitz-1992-lambda-adic-simple-shimura`). For a division algebra `D` with centre a CM
field `F` and an involution `*` of the second kind, Kottwitz defines the `ℚ`-group `G` with
`G(R) = {x ∈ D ⊗ R | x x* ∈ R^×}` and the multiplier `c(x) = x x*`. He then takes an
`ℝ`-algebra homomorphism `h₀ : ℂ → D ⊗ ℝ` with `h₀(z)* = h₀(z̄)`, notes that
`x ↦ h₀(i)⁻¹ x* h₀(i)` is an involution of `D ⊗ ℝ`, and assumes that this involution is
positive. `K_∞` is the centralizer of `h` in `G(ℝ)`.

Wallach, *Real Reductive Groups I* (1988), §2.1.1, printed p. 42 (source
`wallach-1988-real-reductive-groups-i`): a real reductive group is a finite covering of an
open subgroup `G₀` of the real points `G_ℝ` of a symmetric subgroup `G_ℂ ⊆ GL(n, ℂ)` cut
out by polynomial equations, with Cartan involution `θ(g) = (g⁻¹)*`. The structure
`RealReductiveGroup` is the linear case of this definition, in a finite-dimensional real
algebra with a positive involution; the page of
`Langlands.Representation.RealReductive.Basic` compares the two.

## The Library's objects used

- `Langlands.Shimura.AlgebraInvolution.Points σ ℝ` (module
  `Langlands.Shimura.Unitary.Adelic`) is `(σ.baseChange ℝ).similitudes`, the subgroup of
  `(ℝ ⊗[ℚ] A)ˣ × ℝˣ` of pairs `(x, ν)` with `x σ(x) = ν`
  (`AlgebraInvolution.mem_similitudes_iff`, module `Langlands.Shimura.Unitary.Similitude`).
  These are Kottwitz's real points `G(ℝ)`, recorded with the multiplier `ν = c(x)`. Its
  group, topology and topological group instances are those of the module
  `Langlands.Shimura.Unitary.Adelic`: the subspace topology of `(ℝ ⊗[ℚ] A)ˣ × ℝˣ`, where
  `ℝ ⊗[ℚ] A` carries its module topology; the topological group instance needs
  `Module.Finite ℚ A`. `similitudeReal σ h` is a structure on this topological group, with
  these instances.
- `AlgebraInvolution.ComplexHom (σ.baseChange ℝ)` (module `Langlands.Shimura.Unitary.Domain`):
  an `ℝ`-algebra homomorphism `h.hom : ℂ → ℝ ⊗[ℚ] A` with `σ(h(z)) = h(z̄)`
  (`star_compatible`). Its twist `h.twist` (module `Langlands.Shimura.Unitary.Positivity`)
  is the involution `x ↦ h(-i) σ(x) h(i)` (`ComplexHom.twist_apply`); since
  `h(-i) h(i) = h(i) h(-i) = 1` (`hom_neg_I_mul_hom_I`, `hom_I_mul_hom_neg_I`), this is
  Kottwitz's `x ↦ h₀(i)⁻¹ x* h₀(i)`.
- `AlgebraInvolution.PositiveComplexHom` (module `Langlands.Shimura.Unitary.RealPositivity`):
  a complex homomorphism `h.val` together with the positivity `h.property` of `h.val.twist`
  (`AlgebraInvolution.IsPositive`: `0 < Tr_ℝ(L_{h.twist(x) x})` on `ℝ ⊗[ℚ] A` for `x ≠ 0`),
  which is Kottwitz's positivity assumption.

## The ambient algebra

`SimilitudeAmbient A` is a named copy (a `def`) of the real algebra `(ℝ ⊗[ℚ] A) × ℝ`, with the
ring and `ℝ`-algebra structures of the product and the following instances:

- `FiniteDimensional ℝ (SimilitudeAmbient A)` when `Module.Finite ℚ A`;
- the topology: the product of the module topology of `ℝ ⊗[ℚ] A` and the topology of `ℝ`;
- `IsModuleTopology ℝ (SimilitudeAmbient A)`: this product topology is the module topology
  (Mathlib's `IsModuleTopology.instProd`).

The copy carries a topology without installing one on every tensor product `ℝ ⊗[ℚ] A`. Its
API: the `ℝ`-algebra maps `SimilitudeAmbient.fst` and `SimilitudeAmbient.snd` (the
projections `(x, r) ↦ x` and `(x, r) ↦ r`), `SimilitudeAmbient.ext_iff` and
`SimilitudeAmbient.ext` (an element is determined by its two projections), and the group
isomorphism `SimilitudeAmbient.unitsEquiv : (SimilitudeAmbient A)ˣ ≃* (ℝ ⊗[ℚ] A)ˣ × ℝˣ`
(Mathlib's `MulEquiv.prodUnits`), with the four `rfl` lemmas
`val_fst_unitsEquiv`, `val_snd_unitsEquiv`, `fst_unitsEquiv_symm`, `snd_unitsEquiv_symm`.

## The fields of `similitudeReal σ h`

| Field | Value | Declaration |
|---|---|---|
| `dagger` | `(x, r) ↦ (h(-i) σ(x) h(i), r)`, i.e. `h.twist × id` | `similitudeDagger σ h.val` |
| `dagger_isPositive` | `0 < Tr(L_{(h.twist(x) x, r²)})` for `(x, r) ≠ 0` | `similitudeDagger_isPositive` |
| `toUnits` | `g = (x, ν) ↦ (x, ν)`, the inclusion of the similitudes followed by `unitsEquiv.symm` | `similitudeToUnits σ` |
| `isEmbedding` | `toUnits` is a topological embedding | `isEmbedding_similitudeToUnits` |
| `equations` | `(x, r) ↦ ℓ(x σ(x)) - r ℓ(1)`, one for each `ℓ : Module.Dual ℝ (ℝ ⊗[ℚ] A)` | `similitudeEquations σ` |
| `equations_le` | these are polynomial functions | `similitudeEquations_subset` |
| `hull` | the image of `(σ.baseChange ℝ).similitudes` under `unitsEquiv.symm` | `similitudeHull σ` |

The remaining fields (`mem_hull`, `dagger_mem_hull`, `range_le`, `isOpen_range`,
`dagger_mem_range`) are proved as described below. The lemmas `similitudeReal_dagger`,
`similitudeReal_toUnits`, `similitudeReal_equations` and `similitudeReal_hull` (all `rfl`)
identify the four data fields with the named declarations, and `fst_similitudeDagger`,
`snd_similitudeDagger`, `fst_similitudeToUnits`, `snd_similitudeToUnits` and
`unitsEquiv_similitudeToUnits` compute them.

### Proofs

- *Positivity* (`similitudeDagger_isPositive`). Left multiplication by
  `(h.twist(x) x, r²)` on `(ℝ ⊗[ℚ] A) × ℝ` is the product map of left multiplication by
  `h.twist(x) x` on `ℝ ⊗[ℚ] A` and by `r²` on `ℝ`, so its trace is the sum of the two traces
  (`LinearMap.trace_prodMap'`). The second trace is `r²`. If `x = 0` then `r ≠ 0` and the sum
  is `r² > 0`; if `x ≠ 0` the first trace is positive by `h.property` and the second is
  nonnegative.
- *Embedding* (`isEmbedding_similitudeToUnits`). The inclusion of `σ.Points ℝ` into
  `(ℝ ⊗[ℚ] A)ˣ × ℝˣ` is an embedding for the subspace topology
  (`Topology.IsEmbedding.subtypeVal`), and `(M × N)ˣ ≃ₜ Mˣ × Nˣ` is a homeomorphism
  (Mathlib's `Homeomorph.prodUnits`) for the product topology on `M × N`, which is the
  topology of `SimilitudeAmbient A`.
- *Polynomial equations* (`similitudeEquations_subset`). `(x, r) ↦ ℓ(x σ(x))` is the diagonal
  of the bilinear form `((x, r), (y, s)) ↦ ℓ(x σ(y))`, a polynomial function by
  `bilin_diag_mem_polynomialFunctions`, and `(x, r) ↦ r ℓ(1)` is a multiple of the linear
  functional `snd`.
- *Hull* (`mem_similitudeHull`, used for `mem_hull`). A unit `u = (x, r)` lies in the hull
  if and only if `unitsEquiv u` is a similitude (`mem_similitudeHull_iff_unitsEquiv`), that
  is, `x σ(x) = r · 1` (`AlgebraInvolution.mem_similitudes_iff`). The vector
  `x σ(x) - r · 1` of `ℝ ⊗[ℚ] A` vanishes if and only if every real linear functional
  vanishes on it (`Module.forall_dual_apply_eq_zero_iff`), which is the vanishing of all the
  equations at `u`.
- *Stability of the hull under `†`* (`similitudeDagger_units_mem_similitudeHull`, by
  `twist_mul_baseChange_twist`). If `x σ(x) = r` for a unit `x`, then also `σ(x) x = r`, and
  `σ(h.twist x) = h(-i) x h(i)` by `star_compatible`; hence
  `h.twist(x) σ(h.twist(x)) = h(-i) σ(x) h(i) h(-i) x h(i) = h(-i) σ(x) x h(i) = r`.
- *Image* (`range_similitudeToUnits`, `range_similitudeReal_toUnits`). The image of
  `toUnits` is the whole hull. Hence `range_le` holds, the image is open in the hull
  (`isOpen_range`: its preimage in the hull is everything), and the image is `†`-stable
  (`dagger_mem_range`) because the hull is.

In Wallach's terms the open subgroup `G₀` is the whole group `G_ℝ` of real points.

## The Cartan involution and `K`

The Cartan involution `θ = (similitudeReal σ h).cartan` of
`Langlands.Representation.RealReductive.Basic` is computed for `g = (x, ν)`:

- `similitudeReal_cartan_fst`: the underlying unit of `θ(g)` is `h.twist (x⁻¹)`, that is
  `(h(i)⁻¹ σ(x) h(i))⁻¹`;
- `similitudeReal_cartan_snd`: the multiplier of `θ(g)` is `ν⁻¹`;
- `similitudeReal_cartan_fst_eq_smul`: the underlying unit of `θ(g)` is
  `ν⁻¹ · h(-i) x h(i)`, that is `ν⁻¹ h(i)⁻¹ x h(i)`. Proof: `h.twist` reverses products, so
  `h.twist(x) h.twist(x⁻¹) = 1`, and `x σ(x) = ν` gives
  `ν⁻¹ h(-i) x h(i) · h(-i) σ(x) h(i) = 1`; the two left inverses of `h.twist(x)` agree.

Consequently, when `x` commutes with `h(i)` (as on Kottwitz's `K_∞`, the centralizer of `h`),
the underlying unit of `θ(g)` is `ν⁻¹ x`; the module states this only through the formula
above.

`mem_similitudeReal_maximalCompact`: `g = (x, ν)` lies in
`(similitudeReal σ h).maximalCompact = {g | θ g = g}` if and only if `h.twist(x) x = 1`
and `ν² = 1` (from `RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self`).

## The Harris similitude group

For Harris's unitary data `D : CentralSimpleUnitaryData E F A n` (a totally real field `E`,
a totally imaginary quadratic extension `F`, a central simple `F`-algebra `A` of dimension
`n²` with an involution of the second kind) and signature charts
`C : HarrisSignatureCharts D.toSecondKindInvolution n Φ`,

```
harrisSimilitude D C :
  letI : Module.Finite ℚ A := D.finite_rat
  RealReductiveGroup (SimilitudeAmbient A) (D.rationalInvolution.Points ℝ)
```

is `similitudeReal D.rationalInvolution (D.realPositiveKottwitzHom C)`.
`D.realPositiveKottwitzHom C` (module `Langlands.Shimura.Unitary.RealPositivity`) is
Kottwitz's homomorphism `h₀` with its positivity proved in the Library, and `D.finite_rat`
(module `Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels`) gives the finiteness of
`A` over `ℚ`. The group `D.rationalInvolution.Points ℝ`, with its Library topology, is the
group on which `Langlands.Shimura.KottwitzReal.RealRepresentation D C` acts by its field
`action`. To use the fields of `harrisSimilitude D C`, a context provides an instance of
`Module.Finite ℚ A` (for example `haveI := D.finite_rat`); any two such instances are equal,
so the resulting types agree.
