# Assembling the geometric orbit comparisons

This is the geometric part of the calculation in Waldspurger (2009),
proof of Proposition 4.5, p. 1781. The theorem `heckeOrbit`
uses `iwahoriWeylLift`, `iwahoriIndex` and `heckeTranslationHeight`.
It follows the order of factors in the first integral on that page.

Choose lifts `g, g', g₁, g₂, a` of `n, n', n₁, n₂, n₅`. At each of the two
incident alcoves `At.red_mem_borel_iff` identifies the preimage of the
residual Borel with the pointwise fixer. The residual witnesses then give
`m = g i₂ g' i₁` by `factor_of_residual`. Set

* `d = g g₂ a⁻¹`, a lift of the translation by `l₄`,
* `b' = g₂⁻¹ g' g₁`, a lift of `n₂⁻¹ n' n₁`, and
* `c = g₁⁻¹`, a lift of `n₁⁻¹`.

Conjugating the two incident fixers back to the base alcove gives
`m = d a y b' z c` with `y, z` in the base alcove fixer `L`.
The fixer `L` lies in the base compact by incidence.

For the first height comparison, an element of `L` can be replaced on
the left by an element of the base grade kernel. Since `a` fixes the
base vertex, its inverse conjugates that kernel back into `L`. For the
second comparison first multiply on the left by `d`. The product `d a`
is `g g₂`, and the twisted comparison replaces the conjugate under `g₂`
by a grade kernel element at `v`. Conjugation by the inverse of `g'`
preserves this kernel since `n'` fixes `v`. Transport by the inverse of
`g₁` puts it into `L`. The translation height formula cancels the added
shift, as expressed by `move_middle`.

Finally the lower incident fixer contains the grade kernel at `v` and
is contained in its product with the base compact by `At.lower_factor`.
Conjugation by `c` gives both inclusions needed for the last orbit.
