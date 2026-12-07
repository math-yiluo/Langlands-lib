# Exhaustion of integrals over families of adeles by integrality conditions

Module `Langlands.Global.AdelicCoordinateExhaustion`, namespace
`Langlands.Global.AdelicCoordinateExhaustion`.

For a number field `F` and an index type `ι`, the module treats integrals over the
families `Y : ι → 𝔸_F` of adeles. This is the domain of integration of the Borel
intertwining integrals `GenuineAutomorphic.borelIntertwiningIntegral`, whose
coordinates are indexed by the inversions of a permutation. Let an integrable function
satisfy, at every finite place outside a finite set `S`, a law that multiplies its
integral by a factor `c_v` when the place `v` is added to the integrality conditions,
and suppose the product of the factors `c_v` converges. Then its integral is that
product times its integral over the families integral outside `S`. The module proves
this measure-theoretic statement. The local laws and the convergence of the product
are hypotheses. The convergence does not follow from the local laws.

It follows the module `Langlands.Global.Factors.CuspidalPairEisensteinOpenCellExhaustion`,
which treats adelic matrices of a fixed shape. Here the coordinates are indexed by an
arbitrary finite type. The local adeles `localAdele` and their basic properties are
imported from that module.

## Definitions

- `integralOutside ι S`: the set `U_S` of families `Y : ι → 𝔸_F` such that every
  coordinate `Y i` has integral component at every finite place `v ∉ S`. There is no
  condition at the places of `S` or at the archimedean places. `mem_integralOutside_iff`
  unfolds the definition, and `integralOutside_mono` says that `U_S ⊆ U_{S'}` when
  `S ⊆ S'`.
- `localIntegers ι v`: the additive subgroup `ι → 𝒪_v` of `ι → F_v`, with
  `mem_localIntegers_iff`. `LocalQuotient ι v` is the quotient `(ι → F_v)/(ι → 𝒪_v)`.
- `localFamily v y`: the family with coordinates `localAdele v (y i)`. Each coordinate
  has component `y i` at the finite place `v` and `0` at every other place, including
  the archimedean places. The lemmas are `localFamily_add`, `component_localFamily` and
  `component_localFamily_of_ne`.
- `component v Y`: the coordinates at `v` of a family `Y`, with `component_add` and
  `component_sub`.
- `cell A v y`: the translate of `U_A` by `localFamily v` of the chosen representative
  `Quotient.out y` of the class `y ∈ LocalQuotient ι v`.

## Results

- `isOpen_localIntegers` (for finite `ι`). `ι → 𝒪_v` is open in `ι → F_v`.
- `countable_localQuotient`. For finite `ι` the quotient `(ι → F_v)/(ι → 𝒪_v)` is
  discrete and separable, hence countable. Separability of `F_v` is
  `finiteCompletion_separableSpace`.
- `iUnion_cell` and `pairwise_disjoint_cell`. For `v ∉ A`, the cells `cell A v y`, over
  the classes `y`, partition `U_{A ∪ {v}}`. A family in `U_{A ∪ {v}}` lies in the cell
  of the class of its coordinates at `v`. Two cells meet only if the representatives
  differ by an element of `ι → 𝒪_v`, that is, only if the classes are equal.
- `exists_mem_integralOutside` (for finite `ι`). Every family lies in some `U_A` with
  `A` finite, because each adele is integral at almost all finite places.
- `measurableSet_integralOutside` and `measurableSet_cell`, for the product
  σ-algebra on `ι → 𝔸_F` of the Borel σ-algebra of `𝔸_F` (`ι` countable). `U_S` is a
  countable intersection of preimages of the closed sets `𝒪_v` under the continuous
  coordinate projections. The set of finite places is countable by
  `finitePlace_countable`. A cell is a translate of `U_A`.
- `setIntegral_cell`. For an additively left invariant measure `μ` on `ι → 𝔸_F`, the
  integral of `f` over `cell A v y` is the integral of `Z ↦ f(localFamily v y_0 + Z)`
  over `U_A`, where `y_0` is the representative.
- `setIntegral_cons_eq_mul` (one-place step). Let `v ∉ A`, let `f` be integrable on
  `U_{A ∪ {v}}`, let `c` be a function on `(ι → F_v)/(ι → 𝒪_v)` with `∑_y c(y) = L`,
  and suppose `f(localFamily v y_0 + Z) = c(y) f(Z)` for every class `y` with
  representative `y_0` and every `Z ∈ U_A`. Then
  `∫_{U_{A ∪ {v}}} f dμ = L · ∫_{U_A} f dμ`. The proof sums the integrals over the cells
  (countable additivity, `hasSum_integral_iUnion`) and applies `setIntegral_cell` and the
  local law in each cell.
- `integral_eq_hasProd_mul_setIntegral` (exhaustion). Let `f` be integrable on
  `ι → 𝔸_F` and `S` a finite set of finite places. Suppose that for every finite
  `A ⊇ S` and every finite place `v ∉ A`, `∫_{U_{A ∪ {v}}} f dμ = c_v ∫_{U_A} f dμ`, with
  `c_v` depending only on `v`. If the product `∏_{v ∉ S} c_v` converges to `p` (`HasProd`),
  then `∫ f dμ = p · ∫_{U_S} f dμ`. The sets `U_{S ∪ B}`, over the finite sets `B` of
  places outside `S`, increase and cover `ι → 𝔸_F`. Their integrals tend to `∫ f dμ`
  by continuity of the integral along increasing sets
  (`tendsto_setIntegral_of_monotone`), and by induction on `B`
  they equal `(∏_{v ∈ B} c_v) ∫_{U_S} f dμ`.

The measure is any additively left invariant measure on `ι → 𝔸_F` for the product
σ-algebra (the exhaustion theorem does not need invariance). The product
`Measure.pi (fun _ => ν)` of a σ-finite additively left invariant measure `ν` on `𝔸_F`,
as in `borelIntertwiningIntegral`, is such a measure by Mathlib's instance for products
of invariant measures.

## Use

In the unramified computation of a global intertwining integral, the coordinates are
those of the unipotent group `N_w(𝔸_F)`. The cells are translates by entrywise
addition of coordinates, so the pointwise law of `setIntegral_cons_eq_mul` is a separate
hypothesis that has to be established for the chosen integrand. Right invariance of a
section under the integral points at `v` gives invariance under right multiplication by
integral group elements. This agrees with entrywise addition when the coordinates
form a single root group, as for a simple reflection, where addition of coordinates is
the group law. For a general Weyl element the two differ, and the pointwise law on
additive cells can fail for a spherical section. A route through this module treats
simple reflections and obtains general Weyl elements by length-additive composition of
intertwining operators, as in the local computation of Kazhdan and Patterson,
*Metaplectic forms*, Propositions I.2.3–I.2.4, printed pp. 62–65. The integral over
`N_w(𝔸_F)` with a product of local measures and its tensor product formula on
factorizable sections are Proposition II.1.2 and its proof, printed p. 110. This
module contains only the measure-theoretic decomposition.
