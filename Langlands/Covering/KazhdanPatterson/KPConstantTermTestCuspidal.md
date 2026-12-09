# The test function of a constant term is a cuspidal test function

Module `Langlands.Covering.KazhdanPatterson.KPConstantTermTestCuspidal`, namespace
`Langlands.KazhdanPatterson`.

## Result

`kpConstantTermTestCuspidal : KPConstantTermTestCuspidalStatement.{u, w}` proves the statement
`KPConstantTermTestCuspidalStatement` of the module
`Langlands.Covering.KazhdanPatterson.KPBlockConstantTermCuspidalStepInputs`:

> Let `K` be a number field with compact adele quotient, `D` a Kazhdan–Patterson cocycle datum of
> degree `n` and rank `r` with its adelic cover `E = D.cocycle.Extension`, projection
> `p = kpNumberFieldAdelicProjection D` and rational splitting `σ`, and
> `U = kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ`. Let `φ` be a smooth metaplectic form
> (`IsKPSmoothMetaplecticForm D σ ε φ`) and `P` a block shape such that
> `blockConstantTerm U Q φ = 0` for every block shape `Q` with `P.cuts ⊂ Q.cuts`. Then for every
> continuous `b : (Fin P.length → ℝ) → ℝ` the function
> `χ(e) = conj (φ_P(e)) · b (blockLogHeight P (p e))`, with `φ_P = blockConstantTerm U P φ`
> (`kpConstantTermTest D hOpen hπ hA σ hσ P φ b`), satisfies `IsKPCuspidalTest` along `P`.

`IsKPCuspidalTest` (module `Langlands.Covering.KazhdanPatterson.KPEisensteinCuspidalComponentReduction`)
has four parts: `χ` is continuous; left invariant under `σ γ` for `γ ∈ P(K)`; left invariant
under `U.lift h X` whenever the image of `U.lift h X` lies in the unipotent radical `N_P(𝔸_K)`;
and for every maximal shape `(a, b')` with `0 < a`, `0 < b'` whose radical is not contained in
`N_P`, the average of `χ` along `U.lift` of that radical is `0`.

## Mathematical origin

The statement belongs to the Library's reduction of the detection result, a Kazhdan–Patterson
analogue of Mœglin–Waldspurger, *Spectral decomposition and Eisenstein series* (1995),
Proposition I.3.4 (printed pp. 45–46), which serves here only as motivation. The test function
`conj(φ_P) · b(H_P)`, built directly from the constant term `φ_P` with a continuous cutoff `b` of
the height `H_P`, and the argument below are particular to this formalization; they do not follow
a step of the proof of I.3.4. The ingredients are the conventions of Mœglin–Waldspurger for
constant terms, I.2.6 (printed p. 27): `φ_P(g) = ∫_{U(k)\U(𝔸)} φ(ug) du` is left invariant under
`U(𝔸)` and inherits left invariance under the rational points of the Levi, and for cuspidality,
I.2.18 (printed p. 39): a form on `U(𝔸)M(k)\G` is cuspidal when its constant terms along all
parabolic subgroups `P'` with `P₀ ⊆ P' ⊊ P` vanish, `P₀` the minimal standard parabolic
subgroup. Here the constant terms are the iterated averages that define `blockConstantTerm` on
the Kazhdan–Patterson cover. The vanishing averages of `φ_P` along the radicals of the maximal
block parabolic subgroups of `M_P` come from inserting one cut into `P`: the resulting average is
the constant term of `φ` along a strictly finer block shape, which vanishes by hypothesis.
Multiplying by `b(H_P)` keeps all properties, since `H_P` is invariant under `P(K)` and under the
whole upper unitriangular group `N_r(𝔸_K)`. Invariance under `N_P(𝔸_K)` alone would not suffice:
the vanishing averages are taken along block radicals not contained in `N_P`, and `b(H_P)` comes
out of these averages because it is invariant under them.

## Lean proof

Helpers in this module:

- `blockIndex_lt_of_cut`, `exists_cut_of_blockIndex_lt`: a cut `c` of `P` separates the positions
  `≤ c` from the positions `> c` into different blocks, and positions in different blocks are
  separated by a cut.
- `hasZeroLowerLeftBlock_of_mem_parabolic`: a point `γ` of the parabolic subgroup of shape `P` has
  zero lower left block of size `r - k` for every cut step `k` of `P` (`IsCutStep P k`).
- `blockUnipotent_mem_unipotentSubgroup`: the block unipotents of the shape `(c + 1, r - c - 1)`
  of a cut `c` lie in `N_P`.
- `invariant_lift_of_mem_unipotentSubgroup`: given a compatible homomorphic lift `ℓ` of the upper
  unitriangular group, a function left invariant under `U.lift` of the radicals of the cut shapes
  of `P` is left invariant under every `U.lift h X` whose image lies in `N_P`. Proof: write `X` as
  the product of its elementary matrices; each nonzero entry of `n(X)` lies in positions `(i, j)`
  in different blocks, hence above some cut `c`, and its elementary lift is, through `ℓ`, an
  element of `U.lift` of the radical of the shape `(c + 1, r - c - 1)`.
- `blockConstantTerm_lift_mul_of_cut`: `blockConstantTerm U P f` is left invariant under `U.lift`
  of the radical of each cut shape, for `f` continuous and left invariant under the lifts of the
  rational upper triangular matrices (`stepFold_lift_mul` of
  `Langlands.Covering.GenuineBlockAverageCalculus`).

Proof of `kpConstantTermTestCuspidal`. The kernel of `p` is central and killed by `n`
(`kpNumberFieldAdelicProjection_ker_commute`, `kpNumberFieldAdelicProjection_ker_pow`), and
`isCompatibleBorelLift_splitting` supplies a compatible homomorphic lift `ℓ` of the upper
unitriangular group. The smooth metaplectic form `φ` is continuous and left invariant under
`σ(GL_r(K))`, so `IsBorelGood σ φ`, and `φ_P` is again Borel good (`IsBorelGood.stepFold`). The
cutoff factor `β(e) = b (blockLogHeight P (p e))` is left invariant under every `U.lift h Y`,
since `p (U.lift h Y)` is upper unitriangular (`blockLogHeight_mul_of_unitriangular` of
`Langlands.Covering.KazhdanPatterson.BlockLogHeightInvariance`). The four parts:

1. Continuity: `φ_P` is continuous, and `β` is continuous by `continuous_blockLogHeight` and
   continuity of `p` (`kpNumberFieldAdelicProjection_continuous`).
2. Invariance under `σ γ`, `γ ∈ P(K)`: `φ_P` by `stepFold_section_mul`, since `γ` has zero lower
   left block for every cut step; `β` by `blockLogHeight_rational_mul`, since `p (σ γ) = γ`.
3. Invariance under the lifted elements with image in `N_P(𝔸_K)`: `β` as above, and `φ_P` by
   `invariant_lift_of_mem_unipotentSubgroup` applied to `blockConstantTerm_lift_mul_of_cut`.
4. Cuspidality along `M_P`: let `(a, b')` be a maximal shape with `0 < a`, `0 < b'`, whose radical
   is not contained in `N_P`. Then `c₀ = a - 1` is not a cut of `P`
   (`blockUnipotent_mem_unipotentSubgroup`), and `b'` is not a cut step of `P`. Let `Q` be the
   block shape with cuts `P.cuts ∪ {c₀}`, so `P.cuts ⊂ Q.cuts` and the cut steps of `Q` are those
   of `P` together with `b'`. By `stepFold_insert`,
   `blockConstantTerm U Q φ = stepAverage U b' φ_P`, and the left side is `0` by hypothesis. Since
   `β` is invariant under the lifted radical, `blockUnipotentAverage_conj_mul` gives
   `avg(χ) = conj (avg φ_P) · β = conj (stepAverage U b' φ_P) · β = 0`.
