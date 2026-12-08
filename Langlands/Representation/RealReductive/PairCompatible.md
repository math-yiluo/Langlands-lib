# Compatibility of the pair `(𝔤_ℂ, K)` of a linear real reductive group

Module `Langlands.Representation.RealReductive.PairCompatible`, namespace
`Langlands.RealReductive`. The module states, and does not prove, that the pair data
`R.harishChandraPair` of a linear real reductive group satisfy the compatibility conditions
`Langlands.Archimedean.HarishChandraPair.IsCompatible`. In the design note
`notes/representation/real-reductive-groups-design.md` this is statement S1.6.

## The statement

`Langlands.RealReductive.HarishChandraPairCompatibleStatement.{u, v} : Prop` says: for every
ring `𝔸 : Type u` that is a finite-dimensional real algebra carrying its module topology
(`[Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
[IsModuleTopology ℝ 𝔸]`), every topological group `G : Type v`
(`[Group G] [TopologicalSpace G] [IsTopologicalGroup G]`) and every structure
`R : Langlands.RealReductive.RealReductiveGroup 𝔸 G`,

```
R.harishChandraPair.IsCompatible
```

holds. The binders are those of `CartanDecompositionStatement` (module
`Langlands.Representation.RealReductive.CartanDecomposition`) and of
`MaximalCompactStatement`, the parameters of the structure `RealReductiveGroup`; there is no
further hypothesis (no inner type, no connectedness).

The pair data are those of the module `Langlands.Representation.RealReductive.Pair`, used
unchanged. Write `𝔤 = R.lieAlgebra ⊆ 𝔸` (the Lie algebra of the image of `G` in `𝔸ˣ`, with the
commutator bracket), `𝔨₀ = R.realKAlgebra = {X ∈ 𝔤 : X† = -X}`, `K = R.maximalCompact`
(the `g ∈ G` with `(toUnits g)† toUnits g = 1`, `mem_maximalCompact_iff_dagger_mul_self`), and
`𝔤_ℂ = R.complexLieAlgebra = ℂ ⊗_ℝ 𝔤`. Then `R.harishChandraPair` has

- `kAlgebra = R.kAlgebra`, the complex span of the elements `1 ⊗ Y`, `Y ∈ 𝔨₀`
  (`kAlgebra_toSubmodule_eq_span`);
- `realForm = Set.range (X ↦ 1 ⊗ X)`, the image `1 ⊗ 𝔤` of `𝔤`;
- `ad = R.pairAdjoint`, with `Ad(k) (z ⊗ X) = z ⊗ k X k⁻¹` (`pairAdjoint_tmul`,
  `coe_maximalCompactAdjoint`), the product computed in `𝔸`;
- `IsTangent = R.IsPairTangent`: `IsPairTangent γ x` holds when `γ 0 = 1` and `x = 1 ⊗ Y` for
  some `Y ∈ 𝔤` such that the curve `t ↦ toUnits (γ t)` in `𝔸` has derivative `Y` at `0`.

`HarishChandraPair.IsCompatible` (module
`Langlands.Representation.Archimedean.HarishChandraPair`) is a structure with thirteen
fields. For these data they say:

- the real form: `zero_mem_realForm`, `add_mem_realForm`, `smul_mem_realForm` (real
  multiples), `lie_mem_realForm`, `span_realForm` (`1 ⊗ 𝔤` spans `𝔤_ℂ` over `ℂ`),
  `eq_zero_of_I_smul_mem_realForm` (`x, i x ∈ 1 ⊗ 𝔤` only for `x = 0`) and
  `ad_mem_realForm` (`Ad(k)` preserves `1 ⊗ 𝔤`);
- the tangent vectors: `tangent_zero` (a tangent curve passes through `1` at `0`),
  `tangent_mem_kAlgebra` and `tangent_mem_realForm` (a tangent vector lies in `R.kAlgebra`
  and in `1 ⊗ 𝔤`), and `kAlgebra_le_span_tangent` (the tangent vectors span `R.kAlgebra`
  over `ℂ`);
- `tangent_conj`: if `γ` has tangent vector `x`, then `t ↦ k γ(t) k⁻¹` has tangent vector
  `Ad(k) x`, for every `k ∈ K`;
- `hasDerivAt_ad`: if `γ` has tangent vector `x`, then for every `y ∈ 𝔤_ℂ` and every
  complex-linear functional `ℓ` on `𝔤_ℂ`, the function `t ↦ ℓ (Ad(γ t) y)` from `ℝ` to `ℂ` has
  derivative `ℓ ⁅x, y⁆` at `0`.

## Sources and comparison

- A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*,
  Princeton University Press, 1995, `knapp-vogan-1995-cohomological-induction` (SHA-256
  `c41bc01a21f09a611f033a502dcdc3eceb34f4c854c274dbf3bfc7a8bc84d824`; printed p. 67 is PDF
  p. 89). In (1.64), printed p. 67, `(𝔤, K)` is a pair, for a finite-dimensional complex Lie
  algebra `𝔤` and a compact Lie group `K`, if "(i) the complexified Lie algebra `𝔨` of `K` is a
  subalgebra of `𝔤`; (ii) `K` acts on `𝔤` by automorphisms `Ad(k)` extending the adjoint action
  on `𝔨`; and (iii) the differential of `Ad(K)` is `ad(𝔨) ⊆ ad(𝔤)`" (the source's wording, with
  its symbols written in Unicode). The special assumption (1.65), same page, is that "there is
  a real Lie group `G` with complexified Lie algebra `𝔤` such that `K` is a compact subgroup of
  `G` for which `𝔨` and `Ad` are compatible with the definitions imposed by `G`."
- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988,
  `wallach-1988-real-reductive-groups-i` (SHA-256
  `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`; PDF page = printed
  page + 20). In 2.1.1, printed p. 42, a real reductive group is a finite covering of an open
  subgroup `G₀` of the real points of a symmetric subgroup of `GL(n, ℂ)`, and the Cartan
  involution of its Lie algebra is `θ(X) = -X*`. In 2.1.4, printed pp. 43–44, `𝔨` is the
  `+1` eigenspace of `θ`, and "`𝔨` is the Lie algebra of a compact subgroup of `G`. Indeed,
  `𝔨` is the Lie algebra of `G_ℝ` intersected with the orthogonal group of `⟨ , ⟩`" (the
  inner product `⟨X, Y⟩ = -tr(X θ(Y))` on `𝔤`). In 2.1.5, printed p. 44,
  `K₀ = {g ∈ G₀ | θ(g) = g} = G₀ ∩ O(n)`.

Under the dictionary of `Langlands/Representation/RealReductive/Basic.md` (the algebra `𝔸`
with its involution `†` in place of `M_n(ℝ)` with the transpose, and `G = G₀`), `K` is
Wallach's `K₀`, `𝔨₀` is Wallach's `𝔨`, and `(𝔤_ℂ, K)` with this `Ad` is the pair that (1.65)
attaches to the real Lie group `G` and its subgroup `K`: `𝔤_ℂ` is the complexification of the
Lie algebra `𝔤` of `G`, and `Ad` the complex-linear extension of the adjoint action of `K`.
The statement asserts the formal versions of the conditions of (1.64) that `IsCompatible`
records; the fields correspond to them as follows.

- (i) is built into the structure, `R.kAlgebra` being a complex Lie subalgebra. That it is
  the complexified Lie algebra of `K` is expressed through the tangent relation:
  `tangent_mem_kAlgebra` and `kAlgebra_le_span_tangent` say that `R.kAlgebra` is the complex
  span of the tangent vectors of curves in `K` through `1`.
- (ii): `Ad(k)` is a Lie algebra automorphism by the field `ad_lie` of the structure
  (`pairAdjoint_lie`); `tangent_conj` says that it extends the adjoint action of `K`, the
  differential at `1` of conjugation by `k`.
- (iii) is `hasDerivAt_ad`: along a curve with tangent vector `x`, the derivative of
  `Ad(γ(t))` at `0` is `ad(x)`, tested against linear functionals.
- The fields on `realForm` concern the real Lie algebra `𝔤₀` of (1.65) (and of the
  infinitesimal unitarity of Knapp–Vogan (0.5), printed p. 6, used by
  `HarishChandraPair.IsUnitarizable`): `1 ⊗ 𝔤` is a real form of `𝔤_ℂ` stable under `Ad(K)`.

Differences of scope:

- *Compactness of `K` is not part of the statement.* Knapp–Vogan require `K` compact; that
  `R.maximalCompact` is compact (and maximal) is `MaximalCompactStatement`, module
  `Langlands.Representation.RealReductive.MaximalCompactStatement`.
- *Linear groups only*, as for every statement about `RealReductiveGroup`: Wallach's finite
  coverings of `G₀` are outside it.
- *Formal conditions.* `IsCompatible` lists necessary conditions on pair data
  (`HarishChandraPair.md`); the tangent relation of `R.harishChandraPair` is moreover the
  genuine one by its definition (see the remarks below).

## Why it holds

This module contains no proof. The argument, field by field, follows; `γ` is a curve in `K`,
and `g(t) = toUnits (γ t) ∈ 𝔸`, so that `g(t)† g(t) = 1` for every `t`.

*Real form.* `X ↦ 1 ⊗ X` is an injective map of real Lie algebras from `𝔤` to `𝔤_ℂ`:
`1 ⊗ X + 1 ⊗ X' = 1 ⊗ (X + X')`, `(r : ℂ) (1 ⊗ X) = r ⊗ X = 1 ⊗ r X` for real `r`, and
`⁅1 ⊗ X, 1 ⊗ X'⁆ = 1 ⊗ ⁅X, X'⁆` (`LieAlgebra.ExtendScalars.bracket_tmul`). So its image is
closed under `0`, sums, real multiples and brackets. It spans `𝔤_ℂ`, since
`z ⊗ X = z (1 ⊗ X)`. Since `1, i` is a basis of `ℂ` over `ℝ`, every element of `ℂ ⊗_ℝ 𝔤` is
uniquely `1 ⊗ X + i ⊗ X'`; if `x = 1 ⊗ X` and `i x = i ⊗ X = 1 ⊗ X''`, uniqueness gives
`X = 0`. Finally `Ad(k) (1 ⊗ X) = 1 ⊗ k X k⁻¹` with `k X k⁻¹ ∈ 𝔤` (`pairAdjoint_tmul`).

*Tangent vectors.* `tangent_zero` and `tangent_mem_realForm` are parts of the definition of
`IsPairTangent`. For `tangent_mem_kAlgebra`, let `γ` have tangent vector `1 ⊗ Y`, so `g` has
derivative `Y` at `0` and `g(0) = 1`. The map `†` is real-linear on the finite-dimensional
space `𝔸`, hence continuous, and multiplication is continuous and bilinear, so the product
rule applies to the constant function `t ↦ g(t)† g(t) = 1`: its derivative at `0` is
`Y† g(0) + g(0)† Y = Y† + Y = 0`. So `Y† = -Y`, that is `Y ∈ 𝔨₀`, and `1 ⊗ Y ∈ R.kAlgebra`.
For `kAlgebra_le_span_tangent`: for `Y ∈ 𝔨₀` the one-parameter subgroup
`t ↦ exp (t Y)` lies in `K` and has tangent vector `1 ⊗ Y`
(`isPairTangent_maximalCompactOneParameter`, proved in the module
`Langlands.Representation.RealReductive.Pair`), and the elements `1 ⊗ Y`, `Y ∈ 𝔨₀`, span
`R.kAlgebra` (`kAlgebra_toSubmodule_eq_span`). Together, the tangent vectors are exactly the
elements `1 ⊗ Y` with `Y ∈ 𝔨₀`.

*Conjugation.* Let `γ` have tangent vector `1 ⊗ Y` and let `k ∈ K`, `u = toUnits k`. The
curve `t ↦ k γ(t) k⁻¹` passes through `k 1 k⁻¹ = 1`, and its image in `𝔸` is
`t ↦ u g(t) u⁻¹`. Left and right multiplication by fixed elements are linear maps of the
finite-dimensional space `𝔸`, hence continuous, so this curve has derivative `u Y u⁻¹` at `0`.
This is the element `Ad(k) Y = R.maximalCompactAdjoint k Y` of `𝔤`
(`coe_maximalCompactAdjoint`), and `Ad(k) (1 ⊗ Y) = 1 ⊗ Ad(k) Y` (`pairAdjoint_tmul`), so the
conjugated curve has tangent vector `Ad(k) (1 ⊗ Y)`.

*Derivative of `Ad`.* Let `γ` have tangent vector `1 ⊗ Y`. Since `g(t)† g(t) = 1` and
`g(t)` is a unit, `g(t)⁻¹ = g(t)†`, which has derivative `Y† = -Y` at `0`. For `Z ∈ 𝔤`, the
product rule gives the derivative of `t ↦ g(t) Z g(t)⁻¹ = Ad(γ t) Z` at `0`:
`Y Z · 1 + 1 · Z · (-Y) = Y Z - Z Y = ⁅Y, Z⁆`. Write `y ∈ 𝔤_ℂ` as a finite sum
`y = Σ zᵢ ⊗ Zᵢ`. Then `ℓ (Ad(γ t) y) = Σ ℓ (zᵢ ⊗ Ad(γ t) Zᵢ)`, and each map
`Z ↦ ℓ (zᵢ ⊗ Z)` is real-linear from `𝔤` to `ℂ`; it extends to a real-linear map `𝔸 → ℂ`,
continuous because `𝔸` is finite-dimensional. (This is where finite dimension enters, as
the docstring of `HarishChandraPair.IsCompatible` explains: every complex-linear functional
on the finite-dimensional `𝔤_ℂ` is continuous.) So `t ↦ ℓ (Ad(γ t) y)` has derivative
`Σ ℓ (zᵢ ⊗ ⁅Y, Zᵢ⁆)` at `0`, and this is `ℓ ⁅1 ⊗ Y, y⁆` because
`⁅1 ⊗ Y, zᵢ ⊗ Zᵢ⁆ = zᵢ ⊗ ⁅Y, Zᵢ⁆` (`LieAlgebra.ExtendScalars.bracket_tmul`).

## Remarks

- *The tangent relation is the genuine one.* `IsPairTangent γ x` asks that the derivative
  `Y` of `t ↦ toUnits (γ t)` at `0` lie in `𝔤`. For a curve in `K` through `1` that is
  differentiable at `0`, this is automatic: the image of `K` in `𝔸ˣ` is closed, and
  `exp (t Y) = lim_{m → ∞} g(t/m)^m` lies in it for every real `t`, so `Y` lies in the Lie
  algebra `R.compactLieAlgebra` of `K` (module
  `Langlands.Representation.RealReductive.CartanDecomposition`), which is contained in `𝔤`
  since `K ⊆ G`. Hence every curve in `K` through `1` that is differentiable at `0` is a
  tangent curve, with its derivative as tangent vector. This module does not state this.
  `Pair.md` compares the formulation in `𝔸` with differentiability in the exponential chart
  of `G` at `1`.
- *Role.* `HarishChandraPair.IsGKModule`, `IsUnitarizable` and `cohomology` are defined for
  arbitrary pair data; `HarishChandraPair.lean` describes the conditions on the data under
  which they have their classical meanings. For `R.harishChandraPair`, the present
  statement supplies those of these conditions that `IsCompatible` records: the real form
  stable under `Ad`, the tangent vectors spanning `𝔨`, and the conjugation and derivative
  properties of tangent curves.
