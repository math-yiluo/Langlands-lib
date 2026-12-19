# The twisted square of an invariant pairing: proof

`Langlands.Endoscopy.Parameter.twistedSquare` proves
`Langlands.Endoscopy.Parameter.TwistedSquareStatement`.

Let `B` be a nondegenerate pairing with `B (ρ (c g) x) (ρ g y) = B x y`
(`IsInvariantPairing D ρ B`), and write `R = ρ(d)`. The helper results in
`TwistedSquare` are: `eq_of_pair` (two vectors with equal pairings against every
`y` are equal, by nondegeneracy), `mulVec_mul` (`ρ a (ρ b x) = ρ (a b) x`) and
`d_mul_c` (`d · c g = c⁻¹(g) · d`, from `c (c x) = d⁻¹ x d`,
`ConjugationData.twice`, applied to `x = c⁻¹(g)`).

## Existence and uniqueness

The pairing `C x y = B y (R x)` is a bilinear form, and
`LinearMap.BilinForm.symmCompOfNondegenerate C B` is the unique endomorphism `S`
with `B (S x) y = C x y`. Any other `S'` with the same property agrees with it on
every `x` by `eq_of_pair`.

## Properties of any twisted square `S`

* **Commutes with `ρ`.** Every vector is `ρ g y` for some `y`, since `ρ g` is
  invertible. The defining relation, `d_mul_c` and invariance under `c⁻¹(g)` give
  `B (S (ρ (c g) x)) (ρ g y) = B (ρ g y) (ρ (c⁻¹ g) R x) = B y (R x) = B (S x) y`,
  and invariance under `g` gives `B (ρ (c g) S x) (ρ g y) = B (S x) y`.
  `eq_of_pair` gives `S ρ (c g) = ρ (c g) S`, and substituting `c⁻¹ g` gives
  `S ρ g = ρ g S`.
* **Preserves `B`.** The defining relation, used twice, gives
  `B (S x) (S y) = B (S y) (R x) = B (R x) (R y)`, and invariance under `g = d`
  (`c d = d`, `D.fixed`) gives `B x y`.
* **Orthogonality.** For `S x = a x`, `S y = b y`, preservation gives
  `a b · B x y = B x y`, so `B x y = 0` when `a b ≠ 1`.
* **Parity on eigenspaces.** For `S x = ε x`,
  `B y (R x) = B (S x) y = ε · B x y`.
* **Parity iff scalar.** If `B x y = ε · B y (R x)` with `ε = ±1`, then
  `B (S x) y = B y (R x) = ε · B x y = B (ε x) y`, so `S = ε • 1`; conversely
  `S = ε • 1` and `ε² = 1` give the parity relation.
* **Nondegenerate pairing of `a` with `a⁻¹`.** If `S` is semisimple, its eigenspaces
  span the whole space (`IsSemisimple.iSup_eigenspace_eq_top`, which uses that `ℂ`
  is algebraically closed). If `x` lies in the `a`-eigenspace and is orthogonal to
  the `a⁻¹`-eigenspace, it is orthogonal to every eigenspace (for `b ≠ a⁻¹` by the
  orthogonality above), hence to everything (`Submodule.iSup_induction`), and
  `x = 0` by nondegeneracy.

The Lean proof depends only on the standard axioms.
