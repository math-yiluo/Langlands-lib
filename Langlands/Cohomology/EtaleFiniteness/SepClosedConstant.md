# From algebraically closed to separably closed base fields

This module proves `Langlands.Cohomology.finite_H_constantZMod_of_isSepClosed`.
Its hypothesis `h` states: for every algebraically closed field `k : Type u`,
every scheme `Y` with a proper morphism `g : Y ⟶ Spec k`, every prime `ℓ` and
every `q : ℕ`, the group `Sheaf.H (Y.constantZMod ℓ) q` is finite. The
conclusion is the same finiteness for a scheme `X` with a proper morphism
`f : X ⟶ Spec K`, where `K` is only separably closed.

Here `Y.constantZMod ℓ` is the constant sheaf with value `ULift (ZMod ℓ)` on
the small étale site of `Y`, valued in `AddCommGrpCat.{u + 1}`
(weil-conjectures module `WeilConjectures.AlgebraicGeometry.Sites.Kummer`),
and `Sheaf.H` is Mathlib's sheaf cohomology. Only the standard axioms
`propext`, `Classical.choice` and `Quot.sound` are used.

## Proof

Let `K̄ = AlgebraicClosure K` and `t : Spec K̄ ⟶ Spec K` the induced morphism.
Since `K` is separably closed, `K̄ / K` is purely inseparable, and the
weil-conjectures package provides, by instance search, that the base change
`pullback.fst f t : X ×_K K̄ ⟶ X` is a universal homeomorphism. The second
projection `pullback.snd f t : X ×_K K̄ ⟶ Spec K̄` is proper, as a base change
of `f`, so `h` gives finiteness of `Sheaf.H ((X ×_K K̄).constantZMod ℓ) q`.

The pullback of `X.constantZMod ℓ` along `pullback.fst f t` is isomorphic to
`(X ×_K K̄).constantZMod ℓ` (`Scheme.upperStarConstantSheafIso`), so
`Sheaf.H` of the pullback is finite too (`finite_H_of_iso`). Topological
invariance of étale cohomology (Stacks Project, Tag 03SI), available as the
additive equivalence `Etale.cohomologyEquiv` from `Hq(X, F)` to
`Hq(X ×_K K̄, pullback of F)` for a universal homeomorphism, injects
`Sheaf.H (X.constantZMod ℓ) q` into a finite group.
