# Periodic holomorphic cocycles: hermitian metrics and unitary trivializations

Module `Langlands.Analysis.SeveralComplex.PeriodicCocycle`, namespace
`Langlands.Analysis.SeveralComplex`.

Throughout, `V` is a finite-dimensional complex normed space, `b` a real basis of `V`
indexed by a finite type `J`, and `Λ` the lattice of the points
`latticePoint b m = ∑ⱼ mⱼ bⱼ`, `m : J → ℤ` (from `Langlands.Analysis.PeriodicFourier`).

## The structure

`PeriodicCocycle b ι` bundles, for an index type `ι` (not assumed finite):

- an open cover `W : ι → Set V` of `V` (`isOpen_W`, `exists_mem_W`) that is `Λ`-periodic:
  `z + latticePoint b m ∈ W i ↔ z ∈ W i` (`mem_W_add`);
- transition functions `G : ι → ι → V → ℂ`, each `G i j` complex differentiable on
  `W i ∩ W j` (`differentiableOn_G`), nonvanishing there (`G_ne_zero`), `Λ`-periodic on all of
  `V` (`isPeriodic_G`), and satisfying the cocycle identity `G i j * G j k = G i k` on
  `W i ∩ W j ∩ W k` (`G_mul`).

This is the pullback to `V` of the transition data of a holomorphic line bundle on the
complex torus `V / Λ`, written in local frames `e i` on `W i` with `e j = G i j • e i`.
A family of functions `c i`, each holomorphic and nowhere zero on `W i`, with
`c j = G i j * c i` on `W i ∩ W j` is then a trivialization of the pulled-back bundle: the
sections `c i⁻¹ • e i` agree on overlaps and glue to a nowhere-vanishing holomorphic frame.

## Results

- `exists_gridBox_subset_W`: there is `M ≥ 2` such that every box `gridBox b M k` of
  `Langlands.Analysis.PeriodicGrid` lies in some `W i` (`exists_gridBox_subset`).
- `gridBox_add_subset`: if `gridBox b M q ⊆ W i`, then also `gridBox b M (q + M • m) ⊆ W i`
  for every `m` (periodicity of the cover and `gridBox_add_latticePoint`).
- `G_self`: `G i i = 1` on `W i` (cocycle identity for `i, i, i` and `G i i ≠ 0`).
- `contDiffAt_norm_sq_G`: `‖G i j‖²` is real smooth near every point of `W i ∩ W j`
  (`contDiffAt_real_of_differentiableOn` from `Langlands.Analysis.SeveralComplex.LeviForm`).
- `exists_metric` (**hermitian metrics**): there are functions `φ i : V → ℝ`, real smooth on
  `W i`, positive on `W i`, `Λ`-periodic, with `φ j = ‖G i j‖² φ i` on `W i ∩ W j`. These
  transform like `‖e i‖²` for frames with `e j = G i j • e i`, so `‖e i‖² = φ i` defines a
  smooth hermitian metric on the line bundle on `V / Λ`.

  Proof: choose `M` as in `exists_gridBox_subset_W` and, for each `q`, an index `σ q` with
  `gridBox b M q ⊆ W (σ q)`. By `gridBox_add_subset` and `exists_isClosed_gridBump` there is a
  closed set `C q ⊆ W (σ q)` outside which `gridBump b M q` vanishes. Put
  `φ i z = ∑_{q ∈ gridReps M} gridBump b M q z * ‖G (σ q) i z‖²`. Each summand is smooth on
  `W i`: near a point of `C q` both factors are smooth, and near a point outside the closed
  set `C q` the summand is `0`. Positivity: some bump with `q ∈ gridReps M` is positive at `z`
  (`exists_gridBump_pos`), and then `z ∈ W (σ q)`, so `‖G (σ q) i z‖² > 0`. Periodicity
  follows from that of the bumps and of `G`. The transformation rule follows termwise from
  `G (σ q) j = G (σ q) i * G i j` wherever the `q`-th bump is nonzero.
- `exists_unitary_trivialization` (**unitary trivialization of a flat cocycle**): let
  `p i : V → ℝ` be `C²` on `W i` with vanishing Levi form (`leviForm (p i) z = 0` for
  `z ∈ W i`) and `p j = p i + log ‖G i j‖²` on `W i ∩ W j`. Then there are functions
  `c i : V → ℂ`, complex differentiable and nonvanishing on `W i`, with `c j = G i j * c i` on
  `W i ∩ W j` and `‖c i‖² = exp (p i)` on `W i`. Geometrically, `‖e i‖² = exp (p i)`
  defines a flat hermitian metric, and the theorem gives the pulled-back bundle on the
  simply connected space `V` the holomorphic frame `c i⁻¹ • e i` of norm `1`; the proof makes
  this concrete on a grid.

  Proof. Choose `M` and `σ` as before.

  1. On each box `B_k = gridBox b M k` (open and convex), `p (σ k)` is pluriharmonic, so by
     `exists_differentiableOn_re_eq` it is the real part of a holomorphic `g k`; put
     `h k = exp (g k / 2)`, holomorphic and nonvanishing on `B_k` with
     `‖h k‖² = exp (p (σ k))`.
  2. On `B_k ∩ B_k'` the quotient `r k k' = h k' / (G (σ k) (σ k') * h k)` is holomorphic and
     of norm `1`, by the transformation rule of `p`. The intersection is convex, hence
     preconnected, and `‖r k k'‖` attains its maximum everywhere on it, so `r k k'` is
     constant there (Mathlib's `Complex.eqOn_of_isPreconnected_of_isMaxOn_norm`).
  3. For adjacent `k, k'` let `γ k k' ∈ Circle` be this constant, evaluated at the point with
     grid coordinates `(kⱼ + 2k'ⱼ)/3`, which lies in both boxes; for non-adjacent indices put
     `γ k k' = 1`. Boxes that meet have adjacent indices (`adj_of_mem_gridBox`), and three
     pairwise adjacent boxes have the common point with coordinates
     `(kⱼ + k'ⱼ + k''ⱼ)/3` (`centroid_mem_gridBox_inter`); evaluating there together with
     `G_mul` shows that `γ` is a cocycle in the sense of
     `Langlands.Combinatorics.GridCocycle.IsCocycle`.
  4. By `IsCocycle.exists_eq_inv_mul` there is `β` with `γ k k' = (β k)⁻¹ * β k'` for adjacent
     `k, k'`. The functions `s k = (β k)⁻¹ * h k` then satisfy
     `s k' = G (σ k) (σ k') * s k` on `B_k ∩ B_k'` and still have `‖s k‖² = exp (p (σ k))`.
  5. With `kr z = (round (M zⱼ))ⱼ` (so `z ∈ B_{kr z}` by `mem_gridBox_round`), put
     `c i z = G (σ (kr z)) i z * s (kr z) z`. For any `k` with `z ∈ B_k` and `z ∈ W i`, step 4
     and `G_mul` give `c i z = G (σ k) i z * s k z`; this local formula yields
     differentiability (near `z`, use the fixed box `B_{kr z}`), nonvanishing, the relation
     `c j = G i j * c i` and `‖c i‖² = ‖G (σ k) i‖² exp (p (σ k)) = exp (p i)`.
