# Iwahori contraction and Jacquet's lemma for unramified unitary similitude groups

The module `Langlands.BaseChange.Unitary.SimilitudeIwahoriContraction` shows that the
standard Iwahori subgroup `C.iwahori` of a similitude model `C : SimilitudeModel S n`
(defined in `SimilitudeIwahori`) is a compact open subgroup. It then checks the conditions
of `Jacquet.IsIwahoriContraction` for a positive elementary parameter `t = π^τ`, whose
scalar `π` has valuation less than one in every coefficient field. Combined with the weak
form of Jacquet's lemma, `Jacquet.fixedJacquetMap_surjective_of_iwahoriContraction` of
`IwahoriContractionAdmissibility`, this lifts Iwahori-fixed vectors of a Jacquet module to
`C.iwahori`-fixed vectors of an admissible representation. For the contraction argument and
Jacquet's lemma see Casselman, *Introduction to the theory of admissible representations of
p-adic reductive groups*, and Borel, *Admissible representations of a semi-simple group over
a local field with vectors fixed under an Iwahori subgroup*, Invent. Math. 35 (1976).

Notation: for `g ∈ C.G` and an index `w`, `g_w = (C.matrixUnit g).val w` is the coefficient
matrix in the local field `B w`, and `|·|_w` is its valuation. For a positive elementary
parameter `p : C.PositiveElementaryParameter π`, write `t = p.t.val`, `τ_w = p.weight w`,
`N`, `M` and `N̄` for the radical, the standard Levi and the opposite radical of `p.shape`,
and `I = C.iwahori`.

## Main results

- `isOpen_iwahori`, `isCompact_iwahori`. These give the open subgroup `iwahoriOpen` and the
  compact open level `iwahoriLevel : Shimura.CompactOpenLevel C.G`. `I` is the intersection
  of the open hyperspecial subgroup `C.K` with the finitely many open conditions
  `|g_w i j|_w < 1` for `j < i`, and it is closed in the compact group `C.K`.
- `PositiveElementaryParameter.isIwahoriContraction` (for `S` a Hausdorff topological ring,
  `n ≠ 0`, and `hπ : ∀ w, |π_w|_w < 1`):
  `Jacquet.IsIwahoriContraction C.iwahoriOpen N M N̄ t`.
- `PositiveElementaryParameter.fixedVectors_iwahori_ne_bot` (with `hπ`). Let `ρ` be an
  admissible representation of `C.G`, and `K` a subgroup of `M` containing a conjugate
  `m (C.leviIwahori p.shape) m⁻¹`. If the Jacquet module `Jacquet.action ρ N M _` has a
  nonzero `K`-fixed vector, then `fixedVectors ρ C.iwahori ≠ ⊥`.
- `SimilitudeElementaryParameter.base_isIwahoriContraction` and `upper_isIwahoriContraction`.
  For an elementary parameter of an unramified similitude datum over a nonarchimedean local
  field `F` of characteristic zero, the base and upper parameters are Iwahori contractions
  for the standard Iwahori subgroups of the base and upper similitude models. The hypothesis
  `hπ` holds because the uniformizer has valuation less than one in `F`
  (`valuation_uniformizer_lt_one`). Its image therefore has powers tending to zero in each
  coefficient field (`tendsto_base_scalar_pow`), and
  `UnramifiedUnitaryDatum.valuation_lt_one_of_tendsto_pow` turns this into valuation less
  than one (`valuation_base_scalar_lt_one`, `valuation_upper_scalar_lt_one`).

## Proofs

**Entries of conjugates.** `t_w` is the diagonal matrix with entries `π_w^{τ_w(i)}`
(`component_t`). Hence `valuation_conj` gives
`|(t^z g t^{-z})_w i j|_w = |π_w|_w^{z (τ_w(i) - τ_w(j))} |g_w i j|_w`. A nonzero entry of
`u - 1` with `u ∈ N` sits at a position where `τ_w(j) < τ_w(i)`; for `l ∈ N̄` it is
`τ_w(i) < τ_w(j)` (`weight_lt_of_mem_standardRadical`,
`weight_lt_of_mem_standardOppositeRadical`). These follow from the block height filtration
and the positivity of `τ`. Conjugation by powers of `t` preserves `N` and `N̄`
(`conj_mem_standardRadical`, `conj_mem_standardOppositeRadical`).

**The conditions of `IsIwahoriContraction`.**

- `mem_levi`: `t` is central in `M`.
- `factor`: `iwahori_factor` of `SimilitudeIwahoriFactorization`.
- `upper`, `lower`: by `mem_iwahori_of_valuation_le`, an element whose entries and inverse
  entries are bounded in valuation by those of an element of `I` lies in `I`. Conjugation by
  `t^z` with `z ≥ 0` does not increase any entry of an element of `N` or of its inverse, and
  similarly for `N̄` with `z ≤ 0` (`conj_mem_iwahori_inf_standardRadical`,
  `conj_mem_iwahori_inf_standardOppositeRadical`).
- `levi`: `t` commutes with `M`.
- `exhaust`: for `x ∈ N`, every entry of `t^r x t^{-r}` and of its inverse is eventually
  integral (`eventually_valuation_conj_le_one`). The conjugate is block upper unitriangular,
  so its entries below the diagonal vanish (`isLowerIwahori_of_mem_standardRadical`). Hence
  it lies in `I` for large `r`.
- `contract`: let `A = I ∩ N̄`, compact since `N̄` is closed
  (`isClosed_standardOppositeRadical`), and let `Z s` be the closed set of `y ∈ A` with
  `t^s y t^{-s} ∈ A`. The sets `Z s` decrease. Their intersection is `{1}`: for `y` in every
  `Z s`, a nonzero entry `y_w i j` of `y - 1` would satisfy
  `|y_w i j|_w ≤ |π_w|_w^s` for all `s`, which is impossible because `|π_w|_w < 1`.
  Compactness of `A` then gives, for an open subgroup `L`, an `s` with `Z s ⊆ L`. For
  `l ∈ A`, `t^{-s} l t^s` lies in `Z s`, hence in `L`.

**Jacquet's lemma.** `fixedVectors_ne_bot_of_map_conj_le` (in namespace `Langlands`, for any
representation of any group) translates a nonzero `K`-fixed vector `x` by `m⁻¹`. It gives a
nonzero vector fixed by `C.leviIwahori p.shape = I ∩ M`. Since `ρ` is admissible, the
`I`-fixed vectors are finite-dimensional, so with `isIwahoriContraction` and
`isCompact_iwahori`, `Jacquet.fixedJacquetMap_surjective_of_iwahoriContraction` lifts this
vector to an `I`-fixed vector of `ρ`. That vector is nonzero because its image is.
