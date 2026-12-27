# Root vectors of the dual Lie algebra and bases of its restricted weight spaces

The module `Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointRoots`
constructs the root vectors of the dual Lie algebra `lie k n` in its standard
matrix realization (module
`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointParameter`). It uses
them for two parts of the classical matrix model in
`ClassicalAdjointParameterStatement`. The first is a basis of each fibre of
the restricted weights indexed by `lines L β`, whose matrices, read through a
conjugating element `h` of the dual Levi subgroup, are root vectors. The second
is the split, unitary and orthogonal pinned models of the diagram action on
these fibres (`SplitModel`, `UnitaryModel`, `OrthogonalModel` of
`Langlands.Endoscopy.GenericIntertwining.PinnedRootMatrices`).
The mathematical setting is Appendix A.6 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin
(arXiv:2410.13504v3, pp. 151–156): the relative root spaces of the dual Lie
algebra are sums of root spaces of the absolute positive roots restricting to
the relative weight, and each root space is spanned by one root vector of a
pinning.
All declarations are in the namespace
`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint`. The module imports
`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointModel` and uses its
coordinate lemmas (`weight_of_lt`, `weight_rev`, `gramSign`, `low`, `blocks_inv`,
`conj_mem`).

## Weights of coordinates

* `dot_weight`: the pairing of the weights of two coordinates `a`, `b` is
  `[b = a] - [k ≠ linear ∧ b = a.rev]`. Hence `weight_injective`: distinct
  coordinates have distinct weights.
* `weight_sub_eq`: two pairs of coordinates `(i, j)`, `(i', j')` with `i ≠ j`
  and the same weight difference are equal, or (outside the linear case)
  exchanged by the form: `i' = j.rev`, `j' = i.rev`.

## Entries of the dual Lie algebra

* `formSign k` is `-1` for the dual group `Sp 2n` (`k = .odd`) and `1`
  otherwise. `gram_transpose`: `gramᵀ = formSign k • gram`.
* `lie_entry` and its converse `mem_lie_of_entry` state membership in `lie k n`
  entrywise: `gramSign (a.rev) X(a.rev, b) + gramSign b X(b.rev, a) = 0`.
* `lie_rev`, `lie_rev_eq_zero`, `lie_eq_zero_of_rev`: the entries at `(i, j)`
  and `(j.rev, i.rev)` determine each other and vanish together.
* `lie_antidiag`: for the orthogonal dual groups the antidiagonal entries
  `X(c, c.rev)` vanish.

## Root vectors

* `rootVec p` is the elementary matrix at the coordinate pair `p`, minus
  (outside the linear case) `gramSign p.1 * gramSign p.2` times the elementary
  matrix at `(p.2.rev, p.1.rev)`. `rootVec_apply` computes its entries.
* `rootVec_mem`: `rootVec p ∈ lie k n`.
* `rootVec_support`: its nonzero entries lie at `p` or at `(p.2.rev, p.1.rev)`.
  So `weight_sub_of_rootVec`: every nonzero entry `(c, d)` has
  `weight c - weight d = weight p.1 - weight p.2`.
* `rootVec_self_ne_zero`: the entry at `p` itself is nonzero unless `p` is an
  antidiagonal pair of an orthogonal dual group.

## Positive roots

* `diff_mem_positive`, `sum_mem_positive`, `double_mem_positive`,
  `axis_mem_positive`: the roots `eᵢ - eⱼ` (`i < j`), `eᵢ + eⱼ` (outside the
  linear case), `2eᵢ` (for `Sp 2n`) and `eᵢ` (for `SO (2n+1)`) are positive.
* `weight_sub_mem_positive`: for coordinates `i < j` the weight difference
  `weight i - weight j` is a positive root, except for an antidiagonal pair of
  an orthogonal dual group.
* `restrict_ne_neg`: for a standard Levi `L`, no positive root restricts to
  the negative of a positive restricted weight `β ∈ positiveWeights L`. The
  proof pairs with the dominant element `L.level` of the split centre
  (`level_mem_splitCenter`).

## Canonical coordinate pairs

* `LeadPair α p`: `p` consists of distinct coordinates with weight difference
  `α`, it is the first of the two pairs exchanged by the form
  (`p.1 + p.2 + 1 ≤ size k n`), and it is not antidiagonal for an orthogonal
  dual group.
* `leadPair_diff`, `leadPair_sum`, `leadPair_double`, `leadPair_axis` give
  such a pair for each type of positive root (`mid n` is the middle coordinate
  of `SO (2n+1)`). Then `exists_lead` gives one for every positive root, and
  `leadPair_unique` shows there is at most one.
* `lead hα` is this canonical pair, with `lead_spec` and `lead_eq`.

## Supported matrices

`supported_blocks_mul` and `supported_mul_blocks`: multiplying a matrix
supported on pairs of class difference `β` (`Supported ξ β`) on either side by a
block diagonal matrix (`Blocks ξ false`) keeps it supported on such pairs.

## Bases of root spaces and fibres

* `rootSpace L β` is the subspace of `lie k n` of matrices supported on pairs
  of coordinates of restricted weight difference `β` (`mem_rootSpace`).
* `leadOf a` is the canonical pair of a positive root `a ∈ lines L β`.
  `rootVec_mem_rootSpace`, `rootVec_lead_self` and `rootVec_lead_ne` show that
  `rootVec (leadOf a)` lies in `rootSpace L β` and is nonzero at `leadOf a`.
  At the canonical pair of any other root in `lines L β` it vanishes.
* `eq_zero_of_lead`: for a standard Levi and `β ∈ positiveWeights L`, an
  element of `rootSpace L β` vanishing at all canonical pairs `leadOf a` is
  zero. A nonzero entry at `(c, d)` with `c < d` comes from the positive root
  `weight c - weight d ∈ lines L β`, and so lies at its canonical pair or at the
  reversed pair (`weight_sub_eq`, `lie_eq_zero_of_rev`). With `c > d` it would
  give a positive root restricting to `-β`, which `restrict_ne_neg` excludes.
  Antidiagonal entries of the orthogonal dual groups vanish by `lie_antidiag`.
* `rootBasis hL hβ : Module.Basis (lines L β) ℂ (rootSpace L β)` is the basis
  of root vectors (`rootFamily_linearIndependent`, `rootFamily_span`,
  `rootBasis_apply`).
* `conjRoot hh hb β` is conjugation `X ↦ h X h⁻¹` by an element
  `h ∈ group k n` that is block diagonal for the restricted weights, as a
  linear automorphism of `rootSpace L β`.
* `fibreEquiv ι L β`: for a linear isomorphism `ι : A ≃ₗ[ℂ] lie k n` from the
  space of a Weil–Deligne representation, the fibre
  `space R (restrict L ∘ weight k n) β` of `R = (lie k n).subtype ∘ₗ ι` is
  identified with `rootSpace L β`.
* `fibreBasis ι hL hβ hh hb` is the basis of that fibre indexed by
  `lines L β` with `fibreBasis_apply`:
  `R (fibreBasis … a) = h * rootVec (leadOf a) * h⁻¹`. `rootFibreBasis` is the
  case `h = 1`, with `rootFibreBasis_apply`: `R (rootFibreBasis … a) = rootVec
  (leadOf a)`.

## Coordinates of the even orthogonal group

* `evenCoord n : Bool × Fin n → Fin (size .even n)` sends `(false, p)` to the
  coordinate of weight `axis p` and `(true, p)` to the reversed coordinate, of
  weight `-axis p`. `evenEquiv n` is the corresponding equivalence
  (`evenCoord_val`, `evenCoord_injective`, `evenCoord_bijective`).
* `evenCoord_rev`: reversal flips the `Bool` component. `middle_evenCoord`: the
  middle exchange `middle .even n` corresponds to `PinnedRoot.swap`, the
  exchange of the two copies of the last axis.

## Pinned models

`pinned_model ι D ht hD hL hβ`: let `D` be a diagram action
(`ClassicalMatrix.Diagram`) on the realization `R = (lie k n).subtype ∘ₗ ι`
that acts by the identity when `η g = 1` and by `twistLie t` otherwise (`hD`),
for a form `t` fitting the standard Levi `L`. Then each pinned fibre
`D.pin β`, `β ∈ positiveWeights L`, satisfies `SplitModel`, `UnitaryModel` or
`OrthogonalModel`, according as `t` is split, unitary or nonsplit orthogonal.
All three use the basis `rootFibreBasis`:

* split: the diagram action is trivial on the fibre;
* unitary: the fibre is read by `R` itself, the root vector of `eᵢ - eⱼ` is the
  elementary matrix at `(i, j)`, and `twistLie .unitary` is
  `PinnedRoot.unitary`;
* orthogonal: the fibre is read by `R` reindexed along `evenEquiv n`. The root
  vector of `eᵢ ∓ eⱼ` is `PinnedRoot.vector i j plus`, and conjugation by
  `middle .even n` becomes `PinnedRoot.orthogonal` (`middle_evenCoord`).
