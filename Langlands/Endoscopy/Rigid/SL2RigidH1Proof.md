# Proof: rigid inner twists of `SL₂` over `p`-adic fields

Module `Langlands.Endoscopy.Rigid.SL2RigidH1Proof`, namespace `Langlands.Endoscopy.Rigid.SL2`.

## Main result

`sl2RigidH1 : SL2RigidH1Statement.{u}` proves the Library statement
`Langlands.Endoscopy.Rigid.SL2.SL2RigidH1Statement` (module
`Langlands.Endoscopy.Rigid.SL2Statement`). For a `p`-adic field `F`, a separable closure `K` and
a canonical extension `W` for `GaloisCohomology.Local.invariant F K`:

- `Nat.card (RigidH1 W SL₂(K) center) = 2`;
- the class of a rigid cocycle `z` is non-trivial if and only if every non-zero matrix of
  `twistedFixed W z.val` has invertible determinant.

Source of the statement: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of
Math. 184 (2016) (source id `kaletha-rigid-inner-forms-2016`), Corollaries 3.8 and 5.4 (see
`SL2Statement.md`). The proof is a direct argument for `SL₂` and does not use those corollaries.

## Auxiliary results

- `restrictCocycle_trivial`: the trivial rigid cocycle restricts trivially to `u`.
- `restrictCocycle_eq_one_of_mk_eq_trivial`: a rigid cocycle in the trivial class restricts
  trivially to `u`. If `1 = a⁻¹ z(w) w(a)` for all `w`, then for `w = x ∈ u`, which acts
  trivially, `z(x) = a a⁻¹ = 1`.

## Proof

The local invariant satisfies `IsLocalInvariant` by the Library theorem
`IsLocalInvariant.nonarchimedean`. `K` has characteristic `0` and is separably closed.

*Two classes.* `exists_restrictCocycle_ne_one` (module `SL2RigidExistence`) gives a rigid cocycle
`z₀` with non-trivial restriction to `u`. Every class is `[1]` or `[z₀]`. If
`restrictCocycle W z = 1`, then `z` and the trivial cocycle have the same restriction. Otherwise
`z` and `z₀` have the same restriction by `restrictCocycle_eq_of_ne_one` (module
`SL2RigidRestriction`), with the surjectivity of the level projections from the Library theorem
`Langlands.Endoscopy.Rigid.levelProjSurjective`. In both cases
`rigidH1_mk_eq_of_restrictCocycle_eq` (module `SL2RigidUniqueness`) identifies the classes. The
classes `[1]` and `[z₀]` differ by `restrictCocycle_eq_one_of_mk_eq_trivial`. `Nat.card_eq_two_iff`
concludes.

*The criterion.* If the class of `z` is non-trivial and `X ≠ 0` is fixed with `det X` not a
unit, then `det X = 0` in the field `K`, and `rigidH1_mk_eq_trivial_of_singular` (module
`SL2RigidRestriction`) makes the class trivial, a contradiction. Conversely, if the class is
trivial, `exists_singular_of_rigidH1_mk_eq_trivial` (same module) gives a fixed `X ≠ 0` with
`det X = 0`, which is not a unit.
