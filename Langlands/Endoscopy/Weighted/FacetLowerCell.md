# The inner face terms on one cell of the Levi

This module computes the inner term of a face of a facet parabolic on one cell of a
parabolic of the Levi. It follows formulas (4)–(9) in the proof of Lemme 5.1 of Waldspurger,
*Endoscopie et changement de caractéristique : intégrales orbitales pondérées* (2009), §5.3,
pp. 1788–1790. The inner term is first written as the orbital integral of its average over the
compact (`innerTerm_eq_integral`). On the cell `Q₂(F) K' n` of a parabolic `Q₂ = L₂ U₂` of the
Levi, the average at `m u g n` is the weight of `Q₂` at `g` times a test translated by `u`
(`innerMean_cell`). Integrating over the radical gives the radical test (`radical_cell`), and
integrating over the cell gives a slice integral on `K'` (`innerTerm_cell`).

The facts that the formulas of the source use are hypotheses of the theorems here. They are the
comparison of face weights and heights, the cell data, the radical measure and the radical test
of the varying test. The module adds no statement and does not prove `FaceAverageStatement`.

## Measure theory

- `integral_swap_labels`. Let `K` be an open compact subgroup of a group `G` with Haar measure
  `dg`, and `π : K → A` a locally constant label. Let `f x p = Ψ (π x) p` for `x ∈ K`, with
  each `Ψ (π x)` integrable for a measure `ν`. Then `p ↦ ∫_K f x p dg` is `ν`-integrable, and
  the two iterated integrals of `f` over `K × X` agree. The proof writes the `K`-integral as a
  finite sum over the values of `π`, each weighted by the mass of its fibre. This uses
  `integral_labels` (module `FacetMean`). Neither side needs joint integrability.
- `integral_prod_middle` is Fubini's theorem on `m₁ × (m₂ × m₃)` for s-finite measures, with
  the middle variable integrated first. Suppose `c ∫ f(x, y, g) dm₂(y) = G g x` for
  `m₃`-almost every `g`. Then `c ∫ f = ∫∫ G g x dm₃(g) dm₁(x)`. The proof applies
  `integral_prod` and then `integral_prod_symm`.

## Cells and weights

- `Inherited.Representative.base r g` is the point `n⁻¹ g n` of the original compact `K`, for a
  point `g` of the moved compact `K' = n K n⁻¹` of a representative `r` with `n = r.n`
  (`At.mem_conjugate` with `r.graded.carries`). `Representative.base_mul` states
  `g n = n (n⁻¹ g n)`.
- `weight_eq_of_mem`: the translated weight `J.weight z hz x` of a parabolic `J` is unchanged
  when `x` is multiplied on the right by an integral point of the base model. This follows from
  `faceWeight_integral` (module `FacetWeightSplit`).
- `locallyConstant_weight`: for fixed `x`, `J.weight z hz x` is a locally constant function on
  the orbit quotient of the Levi. It is invariant under right translation by the open subgroup
  of points `c` of the Levi with `x⁻¹ c x` integral (`locallyConstant_of_open_right`).

## The inner mean

Fix a slice `L` of a parabolic `J : Y.Parabolic T q`, a point `z` with `hz`, inner faces `a j`
with parabolics `Q' j`, a compact `U` with inclusion `i : U.Inclusion U₀` and a varying test
`ψ`.

- `Slice.innerMean z hz Q' U i ψ j` is the function on `T_z \ L(F)` that sends `p` to
  `mes(K)⁻¹ ∫_{x ∈ K} innerWeight_j(x, p) · orbitFunction(f_x)(p) dx`. Here `K` is the compact
  of `U` and `f_x` is the inflation of `ψ(J.heightVector x, i.action x)`. It is the average over
  `K` of the integrand of `Slice.innerTerm` (module `FacetFaceTop`).
- `Slice.innerTerm_eq_integral`: if the orbit of `J.point z` is closed, then `innerMean` is
  integrable and `innerTerm = disc(J.point z) · ∫ innerMean dm.ν`. The integrand depends on `x`
  through the inner weight and the label `J.label U i d x`. Both are locally constant
  (`innerWeight_eq_of_mem`, `locallyConstant_label`), so `integral_swap_labels` applies.
  Integrability of each term is `Slice.integrable_test` (module `FacetFaceTop`).

## One cell

Let `J₂ : L.inherited.Parabolic (a j).levi q₂` be a parabolic of the Levi. Let `j₁ : U₁.Inclusion
U` be an inclusion of a compact of the Levi, and `r` a representative of a cell motion `a'` for
`j₁.trans i`. The hypotheses are these:

- `hw`: `Q' j` and `J₂` have the same face weight on the Levi.
- `hq`: left multiplication by a point of `Q₂(F)` shifts the height of `Q' j` by the same amount
  at every point.
- `hp`: the height of `J` is the projection of that of `Q' j`.
- `hj`: `j₁` is the inclusion `J.l` of the Levi.
- `hc`: the outer charts restrict along `j₁.trans i`.

Write `κ_g` for the translated kernel test `(Q' j).translatedKernelTest` (module
`FacetTranslatedMean`) at the height of `Q' j` at `n (n⁻¹ g n)` and at the outer action of
`n⁻¹ g n`.

- `Slice.innerMean_cell` is formulas (4)–(6). At the class of `m u g n` (`m ∈ L₂(F)`,
  `u ∈ U₂(F)`, `g ∈ K'`) the inner mean is `J₂.weight z hz₂ g [m]` times
  `J₂.test z (inflate (κ_g ∘ (a'.move d)⁻¹)) u [m]`.
  - Proof, weight: by `hw`, `levi_mul_unipotent` and `faceWeight_unipotent_mul` (module
    `FacetFaceRadical`), the weight at `m u g n` is that of `J₂` at `m g`. The integral point
    `n` is dropped by `faceWeight_integral`.
  - Proof, kernel: the kernel depends on the height difference at `m u n (n⁻¹ g n) x`. This is
    the height difference at `n (n⁻¹ g n) x` by `hq`, since `m u ∈ Q₂(F)`.
  - Proof, test: the average over `x` is `integral_translatedKernelTest` (module
    `FacetTranslatedMean`), with the heights of `n` and of `n⁻¹ g n` zero by `L.points` and
    `U₁.full` with `Chart.fixes_iff`. The test is moved to the target of the cell by
    `At.moves_of_graded` (module `FacetDoubleCosets`). It is matched with `J₂.test` through
    `GeometricLie.target_smul` and `map_point` (module `LeadingLeviOrbit`).
- `Slice.radical_cell` is formulas (6)–(8). Let `M` be a radical measure of `J₂` at `K'`
  (`RadicalMeasure`, module `FacetRadicalTest`), and let `hr` be `RadicalIntegralStatement`.
  Then `disc(J.point z) / radicalMass(K', 1) · ∫ innerMean(orbitPoint (u g n) x) du` equals
  `disc(J₂.point z) · J₂.weight z hz₂ g x · orbitFunction(inflate(radicalTest(κ_g ∘ …)))(x)`.
  By `innerMean_cell` the weight is constant in `u`, and the rest is
  `RadicalMeasure.integral_test`.
- `Slice.innerTerm_cell` is formulas (4)–(9) on one cell. Assume the orbit of `J.point z` is
  closed, `z` is regular for `T` (`hreg`), and `mL` is the orbit measure of the Levi with the
  transported stabilizer measure (`hm`). Suppose `K'` is compatible with the Levi projection
  (`hD`) and `ψ₂` is, at the height of `J₂` and the action of `g` on the outer grade, the radical
  test of `κ_g` (`hψ`). Then

  `disc(J.point z) · (leviMass(U₁, n) radicalMass(U₁, n))⁻¹ • ∫ innerMean(orbitPoint (u g n) a) d(mL.ν × du × dg|_{K'})`

  equals `mes(K') / leviMass(U₁, n)` times `L₂.integral z hz₂ mL r.moved r.inclusion ψ₂`, the
  normalized slice integral of `L₂` on the moved compact (module `FacetFaceAverage`). The left
  side is the cell's term in `integral_eq_sum_cells` (module `FacetLeviCells`) for the
  integrable function `innerMean`.
  - Proof: the product integral is integrable by `integrable_cell`. `integral_prod_middle`
    integrates the radical first, and `radical_cell` evaluates that integral. The measures are
    s-finite because the quotient `T_z \ L₂(F)` is second countable and locally compact
    (`leftQuotient_isOpenQuotientMap`, `leftQuotient_locallyCompactSpace`) and `mL.ν` is regular
    (`IsCompatible.regular`).
  - Proof, swap: the point `g` enters only through the label `(J₂.weight z hz₂ g, height of
    Q' j at n (n⁻¹ g n), outer action of n⁻¹ g n)`. This label is locally constant by
    `weight_eq_of_mem`, `locallyConstant_height` (module `FacetHeightMass`) and
    `locallyConstant_action`. So `integral_swap_labels` exchanges the integrals over `g` and
    over the orbit quotient, with integrability from `locallyConstant_weight` and
    `integrable_test`.
  - Proof, slice: by `hψ` and `shifted_eq` (module `FacetFaceTop`) the inner integral is the
    shifted orbital integral of `L₂` at `g`, since `J₂.weight` is the Arthur weight of the
    vertices of `J₂`. Finally `radicalMass(U₁, n) = radicalMass(K', 1)` (`radicalMass_moves`),
    and the constants rearrange to `mes(K') / leviMass(U₁, n) · mes(K')⁻¹ · disc / radicalMass`.
    The discriminant factor need not be nonzero.

## Implementation notes

`innerTerm_cell` is checked with `maxHeartbeats 4000000`. Its proof assembles many
elaborations across the Levi realization `L.inherited`, and the file's default of `2200000`
does not suffice.
