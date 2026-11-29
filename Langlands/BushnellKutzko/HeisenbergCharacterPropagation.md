# Propagation of characters through a Heisenberg pair

This module is the finite group theory behind Bushnell–Kutzko (1993), (8.1.7)–(8.1.8),
printed pp. 270–271 (PDF pp. 282–283), of *The admissible dual of GL(N) via compact open
subgroups* (registered source `bushnell-kutzko-1993-admissible-dual-gln`). The source argues
with the unique irreducible representation of `J^m` containing `ϑ`, its induction to `U^m(𝔄)`
and Mackey's restriction formula. The module replaces that argument by a direct computation in
the group algebra `ℂ[G]`, which needs only the hypotheses listed below and no irreducibility.

## Setting

`G` is a finite group, `H ≤ J` subgroups, `ϑ : H →* ℂˣ` a character, `K` a subgroup and
`χ : K →* ℂˣ` a character with `χ(k) = ϑ(k)` for `k ∈ K ∩ H`. The hypotheses on `(H, J, ϑ)` are:

* `hconj`: `J` normalizes `H` and fixes `ϑ` (`y h y⁻¹ ∈ H` and `ϑ(y h y⁻¹) = ϑ(h)`);
* `hrad`: for `x ∈ J \ H` there is `y ∈ J` with `⁅x, y⁆ ∈ H` and `ϑ⁅x, y⁆ ≠ 1`, so the
  radical of the commutator form `(x, y) ↦ ϑ⁅x, y⁆` on `J` is contained in `H`;
* `hint`: `characterSelfIntertwining ϑ ⊆ J`.

## Group-algebra computation

`charIdem H ϑ` is the idempotent `e_ϑ = |H|⁻¹ ∑_{h ∈ H} ϑ(h)⁻¹ h`. The lemmas
`single_mul_charIdem` and `charIdem_mul_single` give `h e_ϑ = e_ϑ h = ϑ(h) e_ϑ`, and
`charIdem_mul_self` proves idempotence. `single_mul_charIdem_comm` shows that elements of `J`
commute with `e_ϑ`, and `charIdem_mul_single_mul_charIdem_eq_zero` that `e_ϑ g e_ϑ = 0` unless
`g` intertwines `ϑ`; hence (`charIdem_mul_mul_charIdem_mem_supportedOn`) every `e_ϑ f e_ϑ` is
supported on `J`.

`avgElem H ϑ K χ J` is `z = ∑_{y ∈ J} e_ϑ (y⁻¹ e_χ y) e_ϑ`. It satisfies `h z = z h = ϑ(h) z`
for `h ∈ H`, commutes with `J`, and is supported on `J`. For `x ∈ J \ H`, choosing `y` as in
`hrad` and comparing the coefficients of `z` at `y⁻¹ (x y)` and `(x y) y⁻¹` gives
`(ϑ⁅x, y⁆ − 1) z(x) = 0`, so `z(x) = 0` (`coeff_avgElem_eq_zero_of_not_mem`). Therefore
`z = |H| z(1) e_ϑ` (`avgElem_eq_smul_charIdem`). The coefficient at `1` is a trace
(`coeff_one_mul_comm`), which gives `z(1) = |J| (e_χ e_ϑ)(1)`, and
`(e_χ e_ϑ)(1) = |K ∩ H| / (|K| |H|)` because `χ` and `ϑ` agree on `K ∩ H`
(`coeff_charIdem_mul_charIdem_one`). So `z(1) ≠ 0` (`coeff_avgElem_one_ne_zero`).

## Main results

* `exists_eigenvector`: for a representation `ρ` of the finite group `G` on a complex vector
  space and a nonzero `v` with `ρ(h) v = ϑ(h) v` for `h ∈ H`, there is a nonzero `w` with
  `ρ(k) w = χ(k) w` for `k ∈ K`. Proof: `ρ(z) v = |H| z(1) v ≠ 0`, so some
  `ρ(e_χ) ρ(y) v` is nonzero, and `ρ(e_χ)` maps into the `χ`-eigenspace
  (`apply_asAlgebraHom_charIdem`).
* `exists_eigenvector_of_quotient`: the same conclusion for an arbitrary group `Γ`, given a
  normal subgroup `N` of finite index with `N ≤ H` and `ϑ` trivial on `N`. The subgroups and
  characters descend to `Γ ⧸ N` (`rangeLift`, `imageMap`), which acts on the `N`-fixed vectors
  of `ρ`, and `exists_eigenvector` applies there.
* `exists_eigenvector_of_le`: the same inside a subgroup `U` of an ambient group `Γ`, with
  `N ≤ H ≤ J ≤ U`, `K ≤ U`, `N` normalized by `U` and of finite index in `U`, and
  `hint` required only for elements of `U`. It applies `exists_eigenvector_of_quotient` to
  `U` with the subgroups `· .subgroupOf U`.
