# Graded indices of the root filtration of the quadratic root parameters

The module `Langlands.GroupScheme.Examples.SU3RootGradedIndex` computes the index of the strict
root filtration in the root filtration of the group `SU3Root.Parameters` of a separable
quadratic extension `L/K`. The answer is a product of residue indices of a valuation. This is
the computation in the proof of Kaletha–Prasad, *Bruhat–Tits theory*, Lemma 3.2.5 (printed
pp. 150–151), done here for the coordinate group itself. The module does not mention reductive
groups or apartments. The comparison with affine root groups is in
`Langlands.Geometry.Building.SU3Regression.RootGradedIndexProof`.

## Setting

`Parameters c` is the group of pairs `(u, v)` with `v + c(v) = u c(u)` and the group law of
KP's `U_{E/F}` (KP (2.7.2)), for a ring involution `c` (module `SU3RootParameters`).
`firstHom c` sends `(u, v)` to `u`. Its kernel `central c` is the subgroup with `u = 0`, which
is central (`central_le_center`). Let `ω` be an additive valuation of the field `L` with values
in `WithTop ℝ` that is invariant under `c`. The Library defines the filtrations
`filtration ω r = {ω(v) ≥ 2r}` and `centralFiltration ω s = {u = 0, ω(v) ≥ s}` (module
`SU3RootFiltration`), and the jump sets `quotientJumpValues ω` and `centralJumpValues ω` (module
`SU3RootQuotientJumps`). `r` is a quotient jump when the closed depth ball at `r` is not
contained in the product of the strict ball with `central c`. `s` is a central jump when the
closed and strict depth balls at `s` of `central c` differ.

## Declarations

* `relIndex_eq_relIndex_map_mul_relIndex_inf_ker`: for a group homomorphism `f : G →* G'` with
  central kernel and subgroups `H ≤ K`,
  `[K : H] = [f K : f H] · [K ∩ ker f : H ∩ ker f]`. Put `N = K ∩ ker f`. Since `N` is central,
  `[N H : H] = [N : N ∩ H]` (`QuotientGroup.quotientInfEquivProdNormalizerQuotient`). The
  product `N H` is `K ∩ f⁻¹(f H)`, so `[K : N H] = [f K : f H]` (`Subgroup.relIndex_comap`).
  The tower law `Subgroup.relIndex_mul_relIndex` combines the two.
* `SU3Root.valuationBall ω r = {x | ω x ≥ r}` and `SU3Root.valuationStrictBall ω r =
  {x | ω x > r}`, additive subgroups of a ring `M` with an additive valuation `ω`.
* `SU3Root.residueIndex ω = [{ω ≥ 0} : {ω > 0}]`. It is the cardinality of the residue ring
  when that is finite and `0` otherwise (`Subgroup.relIndex` is `0` for an infinite index).
* Arithmetic in `WithTop ℝ`: `coe_le_add_coe_self_iff` and `coe_lt_add_coe_self_iff`
  (`ρ ≤ t + ρ ↔ 0 ≤ t`, and the strict version), `coe_lt_halfTop_iff`,
  `coe_double_lt_add_self_iff`, `coe_two_mul_lt_add`, `le_add_add_of_nonneg`,
  `lt_add_add_of_pos`, `lt_add_add_of_nonneg`.
* `Parameters.filtrationPlus ω hinv r = {ω(v) > 2r}`, a subgroup, and
  `Parameters.centralFiltrationPlus ω hinv s = {u = 0, ω(v) > s}`. They are the strict
  versions of the Library's filtrations. `mem_filtrationPlus_iff_depth` restates membership as
  `r < depthA ω p`. `filtration_inf_central` and `filtrationPlus_inf_central` show that
  intersecting with `central c` gives the central filtrations at `2r`.
* `Parameters.scale_mem_filtration`, `scale_mem_filtrationPlus_of_pos` and
  `scale_mem_filtrationPlus`: the scaling `Parameters.scale a`, `(u, v) ↦ (a u, a c(a) v)`,
  adds `2 ω(a)` to `ω(v)` (`omega_second_scale`). So it preserves both filtrations when
  `ω(a) ≥ 0`, and it moves the closed filtration into the strict one when `ω(a) > 0`.
* `Parameters.relIndex_valuationStrictBall`: if `ρ` is a value of `ω`, then
  `[{ω ≥ ρ} : {ω > ρ}] = residueIndex ω`. Multiplication by an element `u` with `ω(u) = ρ`
  carries the balls at `0` onto the balls at `ρ`
  (`valuationBall_eq_map_mulLeft`, `valuationStrictBall_eq_map_mulLeft`), and an injective
  homomorphism preserves relative indices (`AddSubgroup.relIndex_map_map_of_injective`).
* `Parameters.relIndex_map_firstHom` (the first-coordinate graded piece): the index of
  `firstHom (filtrationPlus ω r)` in `firstHom (filtration ω r)` is `residueIndex ω` if `r` is
  a quotient jump and `1` otherwise.
* `Parameters.centralLine hy₀`: for `y₀ ∈ L` with `y₀ + σ(y₀) = 0`, the homomorphism
  `a ↦ (0, a y₀)` from the additive group of `K` to `Parameters`. It is injective for `y₀ ≠ 0`
  (`centralLine_injective`). Every parameter with `u = 0` lies on it (`exists_centralLine_eq`),
  because `v / y₀` is fixed by the conjugation `σ` and so lies in `K`
  (`exists_algebraMap_eq_of_conjugation_eq`).
* `Parameters.relIndex_centralFiltrationPlus` (the central graded piece): for `L/K` separable
  quadratic with `σ`-invariant `ω`, the index of `centralFiltrationPlus ω s` in
  `centralFiltration ω s` is the residue index of the restriction `ω.comap (algebraMap K L)` if
  `s` is a central jump and `1` otherwise.
* `Parameters.relIndex_filtrationPlus` (the graded index):

  ```text
  [filtration ω r : filtrationPlus ω r]
    = (residueIndex ω if r ∈ quotientJumpValues ω, else 1)
      · (residueIndex (ω|_K) if 2r ∈ centralJumpValues ω, else 1).
  ```

## Proofs

**First-coordinate piece.** Suppose `r` is a quotient jump. Choose a parameter `p₀` with
`depthA ω p₀ ≥ r` that is not in the product of the strict ball and `central c`. Then its first
coordinate `u₀` is nonzero (`mem_strict_mul_central_of_first_eq_zero`), so `ρ = ω(u₀)` is
finite. No parameter of `filtrationPlus ω r` has first coordinate `u₀`: if `p` did, then
`p⁻¹ p₀` would be central, and `p₀ = p · p⁻¹ p₀` would lie in the product. It follows that the
image of `filtration ω r` under `firstHom` is the ball `{ω ≥ ρ}` of `L`, and the image of
`filtrationPlus ω r` is the strict ball `{ω > ρ}`:

* an element `x` of the ball is the first coordinate of `scale (x / u₀) p₀`, which lies in the
  filtration because `ω(x / u₀) ≥ 0`. If `ω(x) > ρ`, it lies in the strict filtration.
* if `p` is in the filtration and `ω(u_p) < ρ`, then `a = u₀ / u_p` has `ω(a) > 0`, and
  `scale a p` is in the strict filtration with first coordinate `u₀`, which is impossible. If
  `p` is in the strict filtration and `ω(u_p) ≤ ρ`, the same holds with `ω(a) ≥ 0`.

The index of the balls is `residueIndex ω` by `relIndex_valuationStrictBall`, transported
through `Multiplicative` by `AddSubgroup.relIndex_toSubgroup`. If `r` is not a quotient jump,
every parameter of the filtration is a strict parameter times a central one, so the two images
under `firstHom` coincide and the index is `1` (`Subgroup.relIndex_eq_one`).

**Central piece.** Suppose `s` is a central jump. Then some nontrivial central parameter
`(0, y₀)` has `ω(y₀) = s` (`mem_centralJumpValues_iff`). Then `y₀ + σ(y₀) = 0` and `y₀ ≠ 0`.
Since `ω((0, a y₀)) = ω(a) + s`, the map `centralLine` carries the balls `{ω|_K ≥ 0}` and
`{ω|_K > 0}` of `K` onto `centralFiltration ω s` and `centralFiltrationPlus ω s`. It is
injective, so the index is `residueIndex (ω|_K)`. If `s` is not a central jump, the closed and
strict central balls coincide and the index is `1`.

**Graded index.** Apply `relIndex_eq_relIndex_map_mul_relIndex_inf_ker` to `firstHom`, whose
kernel `central c` is central. The first factor is the first-coordinate piece. The second
factor is the index of `filtrationPlus ω r ∩ central c = centralFiltrationPlus ω (2r)` in
`filtration ω r ∩ central c = centralFiltration ω (2r)`, which is the central piece at `2r`.

## Provenance

This is the computation in the proof of KP Lemma 3.2.5 (printed pp. 150–151), with the exact
sequence `1 → U_{2a} → U_a → U_a/U_{2a} → 1` replaced by the homomorphism `firstHom` with
central kernel. KP identify the outer terms of their exact sequence with graded pieces of `E`
and of its trace-zero line. Here they are computed as indices of valuation balls of `L` and of
`K`. The two jump sets play the roles of KP's sets `J_{a/2a}` and `J_{2a}` (KP Corollary 3.2.4),
but they are defined from the filtration itself and are not computed in this module. The proofs
use no hypothesis on the residue characteristic or on discreteness of `ω`. A jump factor whose
residue ring is infinite contributes `0` to the product, and a depth `r` at which `r` is not a
quotient jump and `2r` is not a central jump has index `1`, whatever the residue rings are.

## Sources

- Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New Approach*, Cambridge University
  Press, 2023 (`kaletha-prasad-2023-bruhat-tits-new-approach`): (2.7.2) (printed p. 110);
  Corollary 3.2.4 and Lemma 3.2.5 with its proof (printed pp. 150–151).
