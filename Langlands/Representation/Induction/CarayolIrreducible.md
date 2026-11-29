# Irreducibility and uniqueness for compact induction from a type

Module: `Langlands.Representation.Induction.CarayolIrreducible`, namespace
`Langlands.Induction.Carayol`.

## Setting

`G` is a topological group and `H` an open subgroup. `J ≤ H` is a compact open subgroup, and
`ρ` is a smooth representation of `J` on a finite-dimensional complex space `W`. The standing
hypothesis is that every element of `G` intertwining `ρ` with itself
(`Langlands.BushnellKutzko.Intertwines ρ ρ x`) lies in `H`. `Λ` is an irreducible smooth
representation of `H` with a nonzero `J`-map `φ₀ : ρ → Λ|_J`, and the sum map `typeSum` from
a direct sum of copies of `ρ` onto `Λ` (module `Langlands.Representation.Induction.CarayolSupport`)
is surjective. Compact induction is the Library's `Langlands.Induction.compactInduced`, with
unit functions `unitFunction` and the coset decomposition `cosetSum`
(module `Langlands.Representation.Induction.OpenAdjunction`).

The results are two conclusions of C. J. Bushnell and P. C. Kutzko, *The admissible dual of
GL(N) via compact open subgroups* (1993), (6.2.2), printed p. 203: irreducibility of
`c-Ind_H^G Λ`, and uniqueness of the inducing representation. The hypotheses are stated for an
abstract type `(J, ρ)`. Both proofs here go through the support lemma of
`Langlands.Representation.Induction.CarayolSupport`, a sufficient criterion on the type that the
Library uses in place of the arguments of the sources.

In the source the two conclusions have different origins. Bushnell and Kutzko compute that the
`G`-intertwining of `Λ` is `E^×J`. They then obtain irreducibility, and supercuspidality, from
H. Carayol, *Représentations cuspidales du groupe linéaire*, Ann. Sci. ÉNS (4) 17 (1984), §1,
Proposition 1.5, printed p. 195. That criterion concerns an open subgroup `H` containing the
centre, with `H` compact modulo the centre. It asks that the restrictions of an irreducible
representation of `H` and of each conjugate by `g ∉ H` to `H ∩ gHg⁻¹` have no common
constituent. For uniqueness, `Λ` and `Λ'` with equivalent compact inductions agree on `F^×J`
and intertwine in `G`. They are therefore equivalent by Bushnell–Kutzko (6.1.2), printed p. 200.
Supercuspidality is not proved in this module. The Library obtains it separately from compactly
supported coefficients, in `Langlands.Representation.Induction.CompactInductionCoefficients` and
`CompactInductionSupercuspidal`.

## Contents

### Evaluation

* `evalLinear H Λ y`: evaluation `f ↦ f(y)` as a linear map on `c-Ind_H^G Λ`.
* `eval_mul_left`: covariance `f(h y) = Λ(h) f(y)` for `h ∈ H`.
* `evalOne H Λ`: evaluation at `1` as an `H`-equivariant map `c-Ind_H^G Λ → Λ`.
* `eq_top_of_unitFunction_mem`: a subrepresentation of `c-Ind_H^G Λ` that contains every unit
  function is everything. Each `f` is the finite sum over cosets `Hx` of the translates by `x⁻¹`
  of the unit functions of `f(x)` (`cosetSum_unitMap`).
* `exists_mem_eval_one_eq`: if `Λ` is irreducible and `X` is a nonzero subrepresentation of
  `c-Ind_H^G Λ`, then every vector of `Λ` is the value at `1` of some `f ∈ X`. The values at `1`
  of `X` form an `H`-stable subspace of `Λ`. It is nonzero, because a nonzero `f ∈ X` has some
  `f(y) ≠ 0`, and `f(y)` is the value at `1` of the translate `y · f ∈ X`.

### Irreducibility

`isIrreducible_compactInduced`: `c-Ind_H^G Λ` is irreducible.

Proof. The unit function of `φ₀(w₀) ≠ 0` is nonzero, so `⊥ ≠ ⊤`. Let `X` be a nonzero
subrepresentation. By `exists_mem_eval_one_eq` evaluation at `1` maps `X` onto `Λ`. Choose a
linear right inverse `s` and put `ψ₀ = s ∘ φ₀ : W → X`. Then `ψ₀(w)(1) = φ₀(w)`, but `ψ₀` need
not be `J`-equivariant. Its image is finite-dimensional, so it has a common open fixer `K` in
`G` (`exists_openSubgroup_forall_apply_eq`). On the open subgroup `N = ker ρ ∩ K` of `J`, the
map `ψ₀` is equivariant. Averaging over `J ⧸ N` (`exists_average`) gives a `J`-map
`Ψ : ρ → c-Ind_H^G Λ` with values in `X`, since `X` is `G`-stable. Evaluation at `1`, as a
`J`-map to `Λ`, already composes with `ψ₀` to the `J`-map `φ₀`, so `Ψ(w)(1) = φ₀(w)`. By the
support lemma `eq_unitFunction`, `Ψ(w)` is the unit function of `φ₀(w)`. So the unit function
of `φ₀(w₀)` lies in `X`. The vectors whose unit functions lie in `X` form an `H`-stable subspace
of `Λ`, since `unitMap` is `H`-equivariant. It contains `φ₀(w₀) ≠ 0`, so it is all of `Λ` by
irreducibility. Hence `X = ⊤` by `eq_top_of_unitFunction_mem`.

### Uniqueness

`nonempty_equiv_of_compactInduced_equiv`: let `Λ'` be a second irreducible representation of
`H` whose `typeSum` is surjective. If `e : c-Ind_H^G Λ ≅ c-Ind_H^G Λ'`, then `Λ ≅ Λ'`. The
hypothesis `hsurj'` on `Λ'` is the one used; `Λ` needs only smoothness, irreducibility and the
nonzero `J`-map `φ₀`.

Proof. Write `U = unitMap : Λ → c-Ind_H^G Λ`. The vectors `v` for which `e(U v)` vanishes off
`H` form an `H`-stable subspace `S` of `Λ`. This uses `U(Λ(h) v) = h · U v`, the
`G`-equivariance of `e`, and `(h · f)(y) = f(y h)`. The map `e ∘ U ∘ φ₀` is `J`-equivariant into
`c-Ind_H^G Λ'`, so by the support lemma `eval_eq_zero_of_notMem` for `Λ'` its values vanish off
`H`. Hence `φ₀(w₀) ∈ S`, and `S = Λ` by irreducibility. The map `T(v) = e(U v)(1)` is an
`H`-map `Λ → Λ'`. It is injective: if `T v = 0`, then `e(U v)` vanishes on `H` by covariance
and off `H` because `v ∈ S`, so `U v = 0` and `v = U(v)(1) = 0`. As `T(φ₀ w₀) ≠ 0` and `Λ'` is
irreducible, `T` is surjective (Mathlib's `Representation.IsIrreducible.surjective_or_eq_zero`).
So `T` is an equivalence.
