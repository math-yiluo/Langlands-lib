# Frobenius descent of geometric cyclic gradings to residual gradings

`Langlands.Endoscopy.Weighted.Facet.geometricDescent` proves
`Langlands.Endoscopy.Weighted.Facet.GeometricDescentStatement` from
[FacetTameDescentModel](FacetTameDescentModel.md) in the same universes and
with no hypothesis beyond those of the statement. Let `k` be a finite field,
`C` a chart over a nonarchimedean local field `F` with residue field `k`,
normalized by the words `w` and realizing a transport `t`, and let `v` be a
position of `t` (`t.Position v`). Suppose that the characteristic of `k`
divides none of the denominators of the root values at `v` for roots in `R`,
and that `WaldspurgerGood N (ringChar k)` and `finrank ℤ D.X ≤ N` hold.
For every `Γ : GeometricGrading t v w` the theorem gives a residual group
`M : Residual t v` and a grading `L : M.Grading` satisfying `L.Descends Γ`.
This is the Frobenius descent step of Waldspurger, *Endoscopie et changement
de caractéristique*, §2.6.

## Proof

The proof applies `geometricDescent_of_frobenius` from
[FacetFrobeniusDescent](FacetFrobeniusDescent.md) to three theorems in order.

1. [`frobeniusForm`](FacetFrobeniusFormProof.md) supplies `E : Γ.Form`.
   The connected reductive group `E.G` over `k` has geometric rank at most
   `finrank ℤ D.X`. Over `AlgebraicClosure k`, the isomorphism `E.ψ`
   carries Frobenius on its points to the twisted Frobenius
   `Γ.twistPoints ∘ Frob`. On Lie algebras the image of its rational vectors
   consists exactly of the vectors fixed by `Γ.twistLie`.
2. [`frobeniusAction`](FacetFrobeniusActionProof.md) supplies `act : E.Action`.
   It gives an action of the `m`-th roots of unity on `E.G` and a smooth
   affine group representing the full fixed subgroup. Over the algebraic
   closure the fixed subgroup inclusion corresponds to `Γ.j`, and a rational
   Lie vector has weight `n` exactly when its image has weight `n` for
   `Γ.action`.
3. [`frobeniusGradeStatement`](FacetFrobeniusGradeProof.md) uses `C.Realizes t`
   and `t.Position v`. If a residue vector belongs to `t.geometricGrade v d`
   and Frobenius fixes it, then it belongs to the common grade `t.grade v d`.

When `d * Γ.m = n` for an integer `n`, `act.range_gradeLie` uses the third
result to identify the image of `t.grade v d` in the rational Lie algebra
with the weight space for `n` modulo `Γ.m`.
The finite group `M.H` consists of the `k`-points of the descended fixed group.
By `act.smul_mem_range` its action preserves these images, so it acts on
the common grades. The reduction uses `act.grading` to construct `L` and
`act.descends` to verify `L.Descends Γ` with `E.ψ` and `act.ψC`.
The reduction needs neither the normalization hypothesis nor the assumptions
on the denominators, `WaldspurgerGood` and the bound by `N`.
