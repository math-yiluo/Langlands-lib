# Lattice sections of the fibre exponentials

The module `Langlands.AbelianScheme.ComplexFamilyPeriods` shows that the kernels of the fibre
exponentials `W.exp q : K → A_q(ℂ)` of `Langlands.AbelianScheme.ComplexFamilyExponential` form
a local system of lattices near the centre `p`: an integral basis of the kernel over `p`
extends to continuous sections `q ↦ sec j q` of kernels which, for `q` near `p`, are again an
integral basis of the kernel over `q`. This is the statement that the period kernel of the
relative exponential is a local system of integral lattices, as in Grothendieck, SGA 7 I,
Exposé IX, §13.1.1–13.1.5; the proof below is a direct argument with the local logarithm and a
compactness argument on the unit cube.

## Preliminaries

- `t2Space_total`: if `S` is separated over `ℂ`, the complex points of the total space with
  `rationalSchemeTopology` form a Hausdorff space. The total space is separated over `ℂ`; the
  Library's `t2Space_schemePointTopology` gives the Hausdorff property for
  `schemePointTopology`, which is transported along the homeomorphism
  `rationalSchemePointHomeomorph`.
- `smul_intCast`: multiplication by the real number `n : ℤ` is `n •`.
- `expTot q v` is the fibre exponential as a point of the total space; `expTot_proj`,
  `exp_eq_zero_iff` (`exp q v = 0` iff `expTot q v` is the zero section over `q`),
  `continuousAt_expTot_comp` (joint continuity in families, from `continuousAt_exp`).
- `exp_sub`, `exp_zsmul`, `exp_sum`, `exp_sum_zsmul`: homomorphism properties on `W.qball`.
- `isDiscrete_ker`: the kernel of `W.exp q` is discrete (balls of radius `r/16` around its
  points meet it only in their centre, by `exp_eq_zero_of_small`).

## Lattice sections

For a vector `c ∈ K`, `W.lam c q = c - W.lg (W.expTot q c)` corrects `c` by the logarithm of
its exponential over `q`. On the open set `W.lamDom c` of points `q ∈ W.qball` with
`W.expTot q c ∈ W.tball` (`isOpen_lamDom`):

- `exp_lam`: `W.exp q (W.lam c q) = 0`, by `exp_lg`;
- `continuousAt_lam`: `W.lam c` is continuous (`continuousOn_lg`, `continuousAt_expTot_const`);
- `mem_lamDom_self`, `lam_self`: if `c` lies in the kernel over `p`, then `p ∈ W.lamDom c`
  and `W.lam c p = c`.

## Frames

A `Frame r` of the window `W` consists of vectors `c : Fin r → K` and an injective continuous
additive map `κ : K → ℝ^r`, real-homogeneous (`κ ((t : ℂ) • k) = t • κ k`), such that
`κ (c j)` is the `j`-th standard basis vector, every `c j` lies in the kernel over `p`, and every
element of that kernel is an integral combination of the `c j`. In other words `c` is a
`ℤ`-basis of the kernel over `p` and `κ` the real coordinates in the corresponding
`ℝ`-basis of `K`.

For a frame `F`:

- `F.sec j = W.lam (F.c j)` are the lattice sections; `F.matOf v` is the real coordinate
  matrix of a family `v` (columns `κ (v j)`), `F.mat q` that of the sections at `q`.
- `F.dom` is the open set (`isOpen_dom`) where all sections are defined, containing `p`
  (`mem_dom_self`); there `exp_sec` and `continuousAt_sec` hold, and `sec_self` says that the
  sections pass through `F.c` at `p`.
- `kappa_sum`, `matOf_c`, `kappa_sum_c`, `mat_self` (`F.mat p = 1`), and `continuousAt_mat`.
- `F.good` is the set of points of `F.dom` where `det (F.mat q) ≠ 0`; it is open
  (`isOpen_good`) and contains `p` (`mem_good_self`). On it the sections are `ℝ`-linearly
  independent (`independent`, `int_independent`) and span `K` over `ℝ`
  (`exists_real_coords`, with coefficients `(F.mat q)⁻¹ *ᵥ κ k`).
- `continuousAt_lincomb`: real combinations of the sections with continuously varying
  coefficients vary continuously.

## Generation of the lattices near the centre

- `eventually_int` (for `S` separated): for each `s ∈ ℝ^r`, for `(q, s')` near `(p, s)` with
  `q ∈ F.good`, if `∑ s'_j sec j q` lies in the kernel over `q` then `s'` is integral. If
  `∑ s_j c j` lies in the kernel over `p`, then `s` is integral (`span_c` and `κ`), and for
  `(q, s')` near `(p, s)` the vector `∑ (s'_j - s_j) sec j q` is in the kernel and smaller than
  `r/16`, hence zero, so `s' = s` by independence. Otherwise the point `expTot q (∑ s'_j sec j q)`
  differs from the zero section over `q` near `(p, s)`, because the points of the total space
  form a Hausdorff space (`t2Space_total`) and both depend continuously on `(q, s')`.
- `eventually_forall_int`: by compactness of the cube `[0, 1]^r` (the tube lemma
  `IsCompact.eventually_forall_of_forall_eventually`), the conclusion of `eventually_int` holds
  for all `s` in the cube at once, for all `q` near `p`.
- `span_sec`: if `q ∈ F.good` satisfies this cube condition, every element of the kernel over
  `q` is an integral combination of the sections `sec j q`: write it in real coordinates,
  subtract the integral parts, and apply the cube condition to the fractional parts.
