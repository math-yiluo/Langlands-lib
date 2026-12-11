# Haar moduli along a product decomposition

Let `N` be a locally compact, Hausdorff, second countable group whose Haar measure is also
right invariant, and let `A`, `B` be locally compact subgroups such that `e : A × B ≃ₜ N` with
`e (a, b) = a b⁻¹` is a homeomorphism.

`mulEquivHaarChar_eq_mul_of_decomposition`: if `α` is a topological automorphism of `N` and
`αA`, `αB` are automorphisms of `A` and `B` agreeing with `α` on them, then
`mulEquivHaarChar α = mulEquivHaarChar αA * mulEquivHaarChar αB`.

Proof. The image `ν` of Haar measure `μ` of `N` under `e⁻¹ : N → A × B` is left invariant on
`A × B`: translating by `(a₀, b₀)` on the left corresponds under `e` to `x ↦ a₀ x b₀⁻¹` on `N`,
which preserves `μ` because `μ` is left and right invariant. So `ν` is a Haar measure of
`A × B`. Under `e`, the automorphism `α` corresponds to the product automorphism
`prodAutomorphism αA αB` of `A × B` (because `α (a b⁻¹) = α a (α b)⁻¹`), so the two have the
same modulus, computed with `ν`. Finally `mulEquivHaarChar_prodAutomorphism` computes the
modulus of a product automorphism on the product Haar measure `haar_A × haar_B` as the
product of the moduli.

This is the standard computation of the modulus of a group action on a unimodular group
that factors as a product of two invariant closed subgroups (compare Bourbaki,
*Intégration*, Ch. VII, §2, no. 9).
