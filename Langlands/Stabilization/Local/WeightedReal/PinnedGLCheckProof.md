# Proof of the pinned twist check for `GL₂` over `ℝ`

The module `Langlands.Stabilization.Local.WeightedReal.PinnedGLCheckProof`
proves `PinnedGLCheckStatement` of the module `PinnedGLCheck` as the theorem
`pinnedGLCheck`.

## The twist on real points

- `map_adjointAt`: for any automorphism `θ` of a group scheme over `ℝ` and
  real points `z`, `y`, the map of real points induced by `adjointAt θ z`
  sends `y` to `z θ(y) z⁻¹`. The proof unfolds `adjointAt` as `θ` followed by
  the inner automorphism of the constant point `z`
  (`comp_innerIso_hom`, `FiniteOrderStableTorusReduction.constantPoint_base`).
- `points_map_contragredient`: through `points`, the contragredient
  automorphism `GeneralLinear.contragredientIso` acts on real points as
  `matrixContragredient`. The rational points equivalence is `pointsEquiv`
  followed by the ring isomorphism `Γ(Spec ℝ, ⊤) ≃ ℝ` on entries; the proof
  uses `pointsEquiv_contragredientIso` and that `matrixContragredient`
  commutes with ring maps (`matrixContragredient_map`).
- `points_twist` (clause 1): combining the two,
  `points (θ x) = J · matrixContragredient (points x) · J⁻¹`.

## The `2 × 2` identities

- `scalar c` is the scalar matrix `c · 1` in `GL₂(ℝ)`; `scalar_commute`
  says it is central, and `points_centralPoint` that `centralPoint c` has
  matrix `scalar c`.
- `J_contragredient`: `J · ᵗx⁻¹ · J⁻¹ = scalar (det x)⁻¹ · x`. The proof
  writes `x⁻¹ = det(x)⁻¹ · adj(x)` (`Matrix.inv_def`), expands the adjugate
  of a `2 × 2` matrix (`Matrix.adjugate_fin_two`) and compares the four
  entries by `simp`.
- `points_twist_scalar` and `entry_twist`: hence
  `points (θ x) = det(x)⁻¹ · points x`, entrywise.
- `mul_J_transpose`: `x J ᵗx = det(x) J` for every real `2 × 2` matrix,
  checked entrywise.

## The clauses

- Clauses 2 and 3: an entry of `θ(x)` is `det(x)⁻¹` times the same entry
  of `x` (`entry_twist`), so zero entries stay zero.
- Clause 4: `det (upper b) = 1`, so `θ` fixes `upper b`.
- Clause 5 (`conj_one`): twisted conjugation in `rationalTwist twist` is by
  definition `x⁻¹ · 1 · θ(x)`; with `points_twist_scalar` and the centrality
  of `scalar`, this is `scalar (det x)⁻¹`, the matrix of
  `centralPoint (det x)⁻¹`.
- Clause 7 (`mem_centralizer_one_iff_det`): membership in the twisted
  centralizer of `1` means `conj x 1 = 1`, i.e. `centralPoint (det x)⁻¹ = 1`;
  comparing the `(0, 0)` entries gives `det x = 1`, and conversely
  `det x = 1` gives `centralPoint 1 = 1`.
- Clause 6: by clause 7 and `mul_J_transpose`, it suffices that
  `det(x) J = J` holds exactly when `det x = 1`, which the `(0, 1)` entry
  of `J` (equal to `1`) shows.
- Clause 8: the chart's point of `1` is `D.point 1 = D.j(1) · D.z = 1`. With
  the hypothesis that `ω` is trivial on `D.stabilizer C`, `weightedOrbit`
  takes its first branch, whose value at the coset of `x` is
  `ω(x) f(conj x (D.point 1))`; clause 5 rewrites the argument of `f`.
