# Block models of multipliable root groups at constant depth

Module `Langlands.BruhatTits.IntegralModels.MultipliableRootBlockModels`. All declarations
are at an arbitrary universe `u`.

## Setting

`F` is a nonarchimedean local field, `K = inertiaFixedField F` its maximal unramified field
with valuation ring `O`, `G` an affine group over `K` with building data `B`, and `a` a
relative root with `2a` again a relative root. `P : ValuedUnitaryRootGroupCoordinates B a`
are valued unitary coordinates `R_{E/K} U_{L/E} → U_a ⊆ G` with
`P.IsDoubleRootCentral` (module `MultipliableRootGroupDoubleCoordinates`): the coordinate
point of `(u, v)` lies in `U_{2a}(K)` exactly when `u = 0`. `ω = P.normalizedValuation`,
`μ = mu P.base P.extension ω`, and `P.latticeDepth y t = c (t - a(y - origin)) - μ/2` are as
in the module `RootDepthKernelMultipliable`.

## Statements

- `Langlands.GroupScheme.rationalPoints_map_map_inv e he S`: for an isomorphism `e : U ≅ W`
  of group schemes over a ring and homomorphisms `q : U → H`, `j : W → H` with `e ≫ j = q`,
  pushing a subgroup `S` of `W(k)` along `e⁻¹` and then along `q` is the same as pushing it
  along `j`.

In namespace `Langlands.Geometry.Building.ValuedUnitaryRootGroupCoordinates`:

- `blockModel P y r` (an abbreviation): the restricted unitary lattice model
  `R_{O_E/O} X_{r',s}` (`canonicalWeilLatticeModel`) with `r' = P.latticeDepth y r` and
  `s = 2 P.latticeDepth y (r/2)`, an integral model over `O` of `R_{E/K} U_{L/E}`.
- `le_val_map_inclusion_iff`: the value of `a` at `y` on the coordinate point of a parameter
  `p = (u, v)` is at least `t` exactly when `ω(v) ≥ 2 latticeDepth y t + μ`.
- `mem_rootGroupPoints_double_iff hP g`: the coordinate point of `g` lies in `U_{2a}(K)`
  exactly when the first coordinate of its parameter is `0`.
- `le_val_double_iff hP h2 y t g hg`: for such a point, the value of `2a` at `y` is at least
  `t` exactly when `ω(v) ≥ 2 latticeDepth y (t/2) + μ`.
- `map_inclusion_mem_map`: a point of a subgroup maps into the image of that subgroup.
- `blockModel_integralPoints_map_subset`, `filtrationBlock_subset_blockModel_integralPoints_map`
  and `blockModel_integralPoints_map hP h2 y r`: for every real `r`, the image in `G(K)` of the
  integral points of `blockModel P y r` is the block `U_{a,y,r} U_{2a,y,r}`
  (`B.apartment.filtrationBlock y (fun _ => r) a`).
- `blockModel_congruenceSubgroupAt y hr n`: for `r ≥ 0` and `n ≥ 1`, the `n`-th congruence
  subgroup of `blockModel P y r` is the integral-point group of `blockModel P y (r + n)`.
- `exists_blockModel_retarget` and `exists_blockModel` (the latter over any valuation ring
  equal to `(MaximalUnramified.valuation F).valuationSubring`): for a representative
  `q : U → G` of the root subgroup of `a` and `r ≥ 0`, there is a smooth model of `U` with
  geometrically connected fibres whose integral points map onto `U_{a,y,r} U_{2a,y,r}` and
  whose `n`-th congruence subgroup maps onto the block at `r + n`.

In namespace `Langlands.BruhatTits.IntegralModels`:

- `multipliableRootBlockModel : MultipliableRootBlockModelStatement`.

## Mathematical origin

Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023), Proposition C.5.1 (printed
p. 703), literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`: for a multipliable
root `a` the group `U_{a,x,r} U_{2a,x,s}` is schematic and connected, with smooth connected
model `𝒰_{a,x,r,s}`, and when `ω(K^×) = ℤ` and `s ≤ 2r` its `n`-th congruence group scheme is
`𝒰_{a,x,r+n,s+n}`. This module treats the constant case `s = r` (for `r ≥ 0`, so that
`s ≤ 2r`), whose group is the block `U_{a,x,r} U_{2a,x,r}` of KP Definition 7.3.3(1). In the
proof of Proposition C.5.1 these models are restrictions of the unitary lattice models of
KP §C.4, whose integral points are `X(K)_r · Z(K)_s` (KP Lemma C.4.2). Here the depths of the
lattice model are computed from the valued coordinates: with `ω` normalized on `E`, the
condition defining `U_{a,y,r}` is `ω(v) ≥ 2r' + μ`, and by axiom V 4 (`φ_{2a} = 2 φ_a` on
`U_{2a}(K)`) the condition defining `U_{2a,y,r}` is `ω(v) ≥ 2 latticeDepth y (r/2) + μ = s + μ`
with `s = 2 latticeDepth y (r/2)`.

## Proof

1. `le_val_map_inclusion_iff` rewrites the value through
   `mem_integralPoints_latticeModel_iff`, `mem_integralPoints_canonicalWeilLatticeModel_iff`
   and `mem_filtrationProduct_double_iff`. `le_val_double_iff` uses the field `double` of the
   root datum valuation (axiom V 4) and `t ≤ 2w ↔ t/2 ≤ w` in `WithTop ℝ`.
2. Block identification. By `mem_integralPoints_canonicalWeilLatticeModel_iff` and
   `mem_filtrationProduct_iff`, a point of `R_{E/K} U_{L/E}(K)` is integral for the block model
   exactly when its parameter is `x z` with `ω(x.2) ≥ 2r' + μ`, `z.1 = 0` and
   `ω(z.2) ≥ s + μ`. The coordinate point of `x` lies in `U_{a,y,r}` and that of `z` in
   `U_{2a,y,r}` by step 1 and `P.IsDoubleRootCentral`. Conversely, a point of `U_a(K)` or of
   `U_{2a}(K) ⊆ U_a(K)` (`RelativeRoot.subgroup_nsmul_le`) is a coordinate point because
   `P.inclusion` represents `U_a`; the same equivalences go backwards.
3. Congruence subgroups. A uniformizer `ϖ` of `O` with `𝔪^k = (ϖ^k)` comes from
   `IntegralModel.exists_valuationSubring_uniformizer`. Its prolonged valuation on `E` is `1`
   (`FieldTheory.henselianSeparableAddValuation_base`), so the normalizing scale `c` is an
   integer `m₁` (`towerScale_spec`) and `ω(ϖ^n) = m₁ n` (`towerNormalizedValuation_algebraMap`).
   `IsRamifiedQuadraticValuation.congruenceSubgroupAt_canonicalWeilLatticeModel` (module
   `SU3RootUnitaryWeilCongruence`, with `s ≤ 2r'` from `latticeDepth_mono` and `r ≥ 0`)
   identifies the `n`-th congruence subgroup with the integral points at depths
   `(r' + m₁ n, s + m₁ n)`. These are the depths of the block model at `r + n`, since
   `latticeDepth` is affine in `t` with slope `c = m₁`.
4. Transport. The isomorphism `e : U ≅ R_{E/K} U_{L/E}` between the two representatives of
   the root subgroup (`isoOfIsRepresentedBy`) satisfies `e ≫ P.inclusion = q`. Retargeting
   the block model along `e⁻¹` keeps the underlying group scheme, so smoothness and
   geometric connectedness (`canonicalWeilLatticeModel_isSmooth`,
   `canonicalWeilLatticeModel_hasGeometricallyConnectedFibres`) are unchanged. Integral points
   and congruence subgroups move along `e⁻¹` (`retarget_integralPoints`,
   `retarget_congruenceSubgroupAt`), and `rationalPoints_map_map_inv` turns their images under
   `q` into images under `P.inclusion`.
5. `multipliableRootBlockModel` takes coordinates seeing the doubled root from
   `exists_valuedUnitaryRootGroupCoordinates_double`. It applies `exists_blockModel` with
   `MaximalUnramified.valuationSubring_eq F`, which identifies the valuation ring of `K` with
   `fixedFieldIntegers F`.

The two inclusions of step 2 are elaborated with `maxHeartbeats 800000`; the rest of the
module uses `400000`.
