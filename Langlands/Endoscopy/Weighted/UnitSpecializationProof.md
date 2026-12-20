# Specialization to a Levi center for the weighted unit: proof

This module proves `UnitSpecializationStatement` from
`Langlands.Endoscopy.Weighted.UnitSpecialization`, the conditional
reduction of Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.4.1 (1), p. 301, to descent in general position,
local tests and defining deformation limits. The two limits follow the proof
of the invariant lemma of II.1.7, pp. 199–203. The four clauses are the
theorems `specializeLimit`, `basisLocallyConstant`, `slicedValue` and
`inducedDescent_of_descentSum`. The last one takes `DescentSumStatement`
from `Langlands.Endoscopy.Weighted.LeviRegrouping` as its hypothesis.
The theorem `unitSpecialization` assembles the four clauses. It discharges
that hypothesis with `descentSum` (module
`Langlands.Endoscopy.Weighted.LeviRegroupingProof`) at the universes
`0` and `e`.

## Generic points and the transfer of limits

`one_mem_closure_positions`: if `SeparatesConstants F S` holds, every
neighborhood of one meets `positions F S`. Otherwise the constant one and
the zero function of the positive span would agree generically near one, and
separation would give `1 = 0`.

`dense_positions`: let `x` be a point and `U` a neighborhood of it. The
characters `eval α` are continuous homomorphisms (`continuous_eval`,
`eval_mul`) to the Hausdorff group `Fˣ`. For `a` near one, `x * a` lies in
`U`, and `eval α (x * a) ≠ 1` for every root with `eval α x ≠ 1`. Choose
such an `a` in `positions F S`. For a root with `eval α x = 1`, the value
`eval α (x * a) = eval α a` is also different from one. So `x * a` lies in
`U ∩ positions F S`.

`specializeLimit` proves `SpecializeLimitStatement`. Density is the first
assertion. For the second, let `N` be a neighborhood of `z`. There is an open
`U` containing one with `f(U ∩ positions F S) ⊆ N`. By continuity of `t`,
generic `b` near one have `t b ∈ U`, and for such `b` the hypothesis says
that `f a = g b` for all generic `a` near `t b`. By density, the generic
locus near `t b` is nonempty (`nhdsWithin_positions_neBot`), so it contains
a point `a ∈ U` with `f a = g b`, and `g b ∈ N`. This uses only the open
neighborhood `U`, which may depend on `N`; no uniformity in `b` is needed.

## Local constancy of root basis sums

`residueNormalizedAbsoluteValue_eventually_eq`: the residue-normalized
absolute value is constant on a neighborhood of each nonzero `x`. By
`residueNormalizedMetric`, the field topology is that of the metric
`|x - y|`. For `|y - x| < |x|` the ultrametric inequality
`residueNormalizedAbsoluteValue_add_le_max` gives `|y| = |x|`.

`basisLocallyConstant` proves `BasisLocallyConstantStatement`. Every root
in a permitted family lies in `S`. If `eval α x ≠ (eval α x)⁻¹`, the element
`eval α x - (eval α x)⁻¹` of `F` is nonzero, and it depends continuously on
the point. So each logarithmic factor of `monomial` is constant near `x`, and
so are the finite products and the finite sum `BasisSum.value`.

## Local constancy on slices

`slicedValue` proves `SlicedValueStatement`. Let `γ` be a sliced family at
`x` with class map `y`. By `equisingularTest` (module
`Langlands.Endoscopy.Weighted.EquisingularSlicesProof`) at the class `y x`,
there is one test `φ`, a finite sum of Levi tests, with `R.r τ = τ φ` for
every distribution `τ` in the geometric span at any class near `y x`. By
continuity of `y` at `x`, this applies to `γ a` for `a` near `x`, and to
`γ x`. Local constancy of `γ` on the fixed test `φ` gives
`R.r (γ a) = γ a φ = γ x φ = R.r (γ x)` near `x`.

## Induced descent

The remaining declarations are in the namespace `WeightedDescent`. Fix a
generator `γ`, an ambient `H`, a term `l` and `L = W.diagram.larger H l`.
Write `Φ = P.partialSum shift γ H L`.

1. `FlatData.sum_bottom`: the inner sum `∑_{B ≤ T} c_B(a) J_B^T((γ_a)^B)`
   is `W.deformation shift γ T a`. The term `B = ⊥` is `(W.form T).r` of
   the shifted generator by `FlatData.bottom`, with coefficient one
   (`coeff_bot`). The terms `⊥ < B ≤ T` are reindexed by `FlatData.terms`
   and agree with the induced terms by `FlatData.larger`, `FlatData.forms`
   and `coeff_of_ne_bot`.
2. `FlatData.partialSum_eq`: at a point where the equisingular descent of
   the first clause of `Specializes` holds, `DescentSumStatement` with the
   flat map's join property `FlatData.joins` regroups `Φ(a)` into
   `∑_T d_M^H(L,T) · W.deformation shift γ T a`. With the defining limits of
   the deformations this gives the first limit
   `Φ → ∑_T d_M^H(L,T) J_M^T(γ)` along the generic locus at one.
3. `FlatData.inducedCoefficient_eq_zero`: `LeviSpaces.d R L B` vanishes
   unless `L ≤ R`, so only rows with `L ≤ R ≤ H` contribute to `Φ`.
4. `FlatData.partialSum_eventually_eq`: at a point `x` where the slices and
   root avoidance of the second clause hold, `Φ` is constant near `x`. In each
   row with `d_M^R(L,B) ≠ 0`, the form factor is locally constant by
   `slicedValue`, and the coefficient is constant for `B = ⊥` and locally
   constant by `basisLocallyConstant` otherwise.
5. `FlatData.partialSum_comp_eq` and `FlatData.tendsto_partialSum_comp`:
   on the second center, `transit` and `induction` with linearity of the
   induction maps and of `Ordinary.r` write `Φ(t b)` as the combination
   `∑_i k_i g_i(b)` of the deformations based at `L` on the induced
   generators. The third clause of `Specializes` then gives the second limit
   `Φ ∘ t → J_L^H(γ^L)` along the generic locus of the second center.

`inducedDescent_of_descentSum`: by step 4, the hypothesis of
`specializeLimit` holds for `f = Φ` and `g = Φ ∘ t`. So `Φ ∘ t` also tends
to the first limit. The generic locus of the second center accumulates at one
by its separation hypothesis, and uniqueness of limits identifies
`J_L^H(γ^L) = ∑_T d_M^H(L,T) J_M^T(γ)`. With `FlatData.forms` this gives the
asserted limit of `Φ`. The equivalence `FlatData.partners` and
`FlatData.determinant` identify the right side with the descent sum over
partners, since the terms with zero determinant vanish. Both sides of
`W.Descends` are linear in the distribution, so `LinearMap.eqOn_span'`
extends the identity from the generators to `W.space`.
