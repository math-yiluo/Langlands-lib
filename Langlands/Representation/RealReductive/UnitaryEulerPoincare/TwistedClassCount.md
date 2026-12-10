# Count of a stable twisted class with regular elliptic norm

The module `Langlands.Representation.RealReductive.UnitaryEulerPoincare.TwistedClassCount` proves
that a `ClozelRealPlace.TwistedStableClass` at a point `δ` of `GL_n(ℂ)` whose twisted norm
`N δ = δ θ(δ)` is regular and elliptic has `2^n` members: the points `δ'` with `N δ'` conjugate to
`N δ` form `2^n` twisted conjugacy classes `{x⁻¹ δ' θ(x)}`. Here `θ(g) = σ(g)⁻¹` with
`σ(X) = J X* J`.

## Results

- `isTwistedConjugate_top_symm`, `isTwistedConjugate_top_trans`: twisted conjugacy under the whole
  group is symmetric and transitive.
- Diagonal points: `diagUnit a` is the diagonal unit with nonzero entries `a`, with `diagUnit_mul`,
  `diagUnit_inv`, `diagUnit_eq_iff`, `unitDiagonal_eq_diagUnit`; `exists_eq_diagUnit_of_commute`:
  a unit commuting with a regular unit that commutes with all diagonal matrices is diagonal;
  `inverseUnits_diagUnit`: `θ(diag(a)) = diag(ā⁻¹)`; `twistedNorm_diagUnit`:
  `N diag(a) = diag(a / ā)`; `twistedConj_diagUnit`: the twisted conjugate of `diag(a)` by
  `diag(x)` is `diag(x_k⁻¹ a_k x̄_k⁻¹) = diag(a_k / |x_k|²)`.
- Signs: `signOf b = ±1`; `eq_of_signOf`: if `x⁻¹ (± e) x̄⁻¹ = ± e` with `x, e ≠ 0`, the two signs
  agree, since `x x̄ = |x|² > 0`; `exists_sign_scale`: a nonzero `a` with `a / ā = e²`, `|e| = 1`, is a
  positive real multiple of `± e`.
- `signedDiagonal e he s = diag(± e_k)` for `|e_k| = 1` and signs `s : Fin n → Bool`, with
  `twistedNorm_signedDiagonal`: its norm is `diag(e_k²)` for every `s`.
- `eq_of_isTwistedConjugate_signedDiagonal`: signed diagonals with a common regular norm are
  twisted conjugate only if their signs agree. A twisted conjugator commutes with the regular
  diagonal norm, so it is diagonal (`exists_eq_diagUnit_of_commute`), and twisted conjugation by a
  diagonal point divides each entry by a positive real (`twistedConj_diagUnit`, `eq_of_signOf`).
- `exists_isTwistedConjugate_signedDiagonal`: every point whose norm is conjugate to the regular
  point `diag(e_k²)` is twisted conjugate to a signed diagonal.
- `twisted_class_count σ hσ μG δ hr hel c M : M.size = 2 ^ n`.

## Proof of `twisted_class_count`

`N δ` is conjugate to `diag(d_k)` with `|d_k| = 1` (`exists_isConj_unitDiagonal`, module
`EllipticPoints`). Put `e_k = exp(i arg(d_k) / 2)`, so `e_k² = d_k`. Every representative of `M` is
twisted conjugate to a signed diagonal `diag(± e_k)`; this assigns to each representative a sign
vector `s ∈ Bool^n`. The assignment is injective because the representatives are pairwise not
twisted conjugate, and surjective because each `diag(± e_k)` has norm `diag(d_k)`, conjugate to
`N δ`, and so is twisted conjugate to a representative (`M.exhaustive`), with
`eq_of_isTwistedConjugate_signedDiagonal`. Hence `M.size = 2^n`.

## Sources

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de
GL(n)*, Publ. Math. IHÉS 73 (1991), printed pp. 124–125 (proof of Lemma 4.5): the `θ`-conjugacy
classes in the stable class are measured by `H¹(ℝ, I_δ)` with `I_δ ≅ U(1)^n`, a group of order
`2^n`. The item *The counts* of the derivation in the Markdown page of
`UnitaryEulerPoincareAssociationStatement` obtains the count in the same cohomological way.

This module does not use Galois cohomology. The classification by the signed diagonals
`diag(± e_k)` and the bijection between the classes and the sign vectors are its own elementary
argument: regularity of the common diagonal norm forces a twisted conjugator between diagonal points
to be diagonal, and twisted conjugation by a diagonal point divides each entry by a positive real,
so distinct sign vectors give distinct classes.
