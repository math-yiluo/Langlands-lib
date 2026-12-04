# Integral period bases of complex abelian families

The module `Langlands.AbelianScheme.ComplexFamilyPeriodBases` turns the lattice sections of
`Langlands.AbelianScheme.ComplexFamilyPeriods` into integral bases of the period lattices
`(u.obj A_q).periodLattice` of a complex exponential system `u` (structure
`ComplexExponentialSystem` of `Langlands.AbelianScheme.ComplexExponentialStatement`), and
computes in these bases the three quantities of `ComplexPeriodNeighborhood`: the matrix of
multiplication by `i`, the matrices of endomorphisms, and the torsion sections. Each is
expressed through the lattice sections in the fixed space `K`, in a form whose continuity in
the base point follows from the continuity results of the earlier modules.

Small helpers: `ofReal_smul_pi` (complex multiplication by a real number on `ℂⁿ` is real
multiplication), `continuous_subtype_of_continuousAt` (a function continuous at every point of
a subset restricts to a continuous function on the subset), `continuousAt_fun_const_smul`.

## Endomorphisms on the total space

`endTot f` is an endomorphism `f : A ⟶ A` of the abelian scheme as a morphism of the total
space over `ℂ`. `fiberPoint_map`: on fibre points, the base change of `f` to the fibre over `q`
(`complexPointMap ((AbelianScheme.baseChange q.left).map f)`) is composition with `endTot f`.

## Linear families intertwined with a continuous map

Let `g` be a self-map of the points of the total space and `φ q : K →ₗ[ℂ] K` a family of linear
maps. The intertwining hypothesis `hφ` says that `expTot q (φ q v) = g (expTot q v)` for every
`q ∈ W.qball` and every `v ∈ K`. Put `lgComp g (q, v) = W.lg (g (expTot q v))`. Its domain
`compDom g` is the set of pairs `(q, v)` with both `q ∈ W.qball` and `g (expTot q v) ∈ W.tball`.
For continuous `g` this set is open (`isOpen_compDom`) and `lgComp g` is continuous at each of
its points (`continuousAt_lgComp`).

- `exp_lgComp_sub`: under `hφ`, for `(q, v) ∈ compDom g`, `lgComp g (q, v) - φ q v` lies in the
  kernel of `W.exp q`.
- `expTot_zero`: for `q ∈ W.qball`, `expTot q 0` is the point of the zero section over `q`.
- `mem_compDom_zero`, `lgComp_zero`: under `hφ`, for `q ∈ W.qball`, the pair `(q, 0)` lies in
  `compDom g` and `lgComp g (q, 0) = 0`.
- `exists_eq_lgComp`: for continuous `g` and under `hφ`, near each `q₀ ∈ W.qball` there are a
  neighbourhood `U` and `δ > 0` such that `φ q v = lgComp g (q, v)` for `q ∈ U` and `‖v‖ < δ`.
  For fixed `q`, the difference
  `lgComp g (q, ·) - φ q` is continuous on the ball, takes values in the discrete kernel
  (`isDiscrete_ker`), and the ball is connected, so it is constant, equal to its value `0` at
  `v = 0`.
- `continuousAt_apply`: for continuous `g`, under `hφ` and for `q₀ ∈ W.qball`,
  `q ↦ φ q (u q)` is continuous at `q₀` for every `u` continuous at `q₀`: near `q₀` it equals
  `N • lgComp g (q, u q / N)` for a fixed large `N`.

## The transported differentials of endomorphisms

`W.endLin u f q` is, for `q ∈ W.qball`, the coordinate differential
`u.coordinateDifferential ((AbelianScheme.baseChange q.left).map f)` of the Library (module
`Langlands.AbelianScheme.ComplexPeriodTorsion`) conjugated by the comparison isomorphism
`W.cmpEquiv hq (u.obj A_q)` of `Langlands.AbelianScheme.ComplexFamilyComparison`, and `0`
outside `W.qball` (`endLin_apply`). `expTot_endLin`: it intertwines the fibre exponentials with
`endTot f`, by the naturality field of the system, `exp_cmpEquiv` and `fiberPoint_map`. So
`continuousAt_apply` applies to it with `g = (· ≫ endTot f)`.

## Integral bases from frames

For a frame `F : W.Frame r`:

- `F.Gen q` says that `q ∈ F.good` and that the cube condition of `span_sec` holds at `q`;
  `eventually_gen` (for `S` separated): it holds near `p` (`isOpen_good` and
  `eventually_forall_int`). `Gen.mem_qball`: such `q` lie in `W.qball`.
- `F.coords q k = (F.mat q)⁻¹ *ᵥ κ k` are the real coordinates of `k` with respect to the
  sections at `q` (`eq_sum_coords`), and `continuousAt_coords`: for `u` continuous at a point of
  `F.good`, `q ↦ F.coords q (u q)` is continuous there (continuity of the matrix inverse at an
  invertible matrix, `continuousAt_matrix_inv`).
- For `F.Gen q` and a complex exponential `e` of the fibre over `q`, `F.perVec hq e j` is the
  period `(cmpEquiv hq e)⁻¹ (sec j q)`. The family is `ℤ`-linearly independent
  (`perVec_linearIndependent`, from `int_independent`) and spans the period lattice
  (`perVec_span`, from `span_sec` and `mem_periodLattice_iff`). `F.perBasis hq e` is the
  resulting basis of `e.periodLattice` over `ℤ` (`perBasis_apply`).
- `equivFun_ofZLatticeBasis`: the coordinates of `(cmpEquiv hq e)⁻¹ k` in the real basis
  `ofZLatticeBasis ℝ` of this integral basis are `F.coords q k`.

## The three quantities in the period bases

- `complexStructure_eq`: the entry `(i, j)` of `complexStructureInPeriodBasis e (F.perBasis hq
  e)` is `F.coords q (I • sec j q) i`, because `cmpEquiv hq e` is `ℂ`-linear.
- `endMatrix_eq`: the entry `(i, j)` of the integral matrix of `u.periodMap` of the base change
  of `f` in the basis `F.perBasis hq (u.obj A_q)`, cast to `ℝ`, is
  `F.coords q (W.endLin u f q (sec j q)) i`.
- `fiberPoint_torsion`: the image in the total space of the Tate section
  `Tate.toSection _ complexTest n (periodTorsionMap n hn (perBasis i))` is
  `W.expTot q ((n : ℂ)⁻¹ • sec i q)` (the Library's `toSection_periodTorsionMap` and
  `exp_cmpEquiv`).
