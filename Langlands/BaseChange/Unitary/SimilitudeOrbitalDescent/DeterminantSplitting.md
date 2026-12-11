# Determinants on invariant subspaces

General linear algebra over a field `F` for an endomorphism `f` of a finite-dimensional
`F`-vector space `V`. These identities split the determinant that defines the relative
discriminant of a parabolic subgroup into contributions of individual root-space layers.

- `det_restrict_congr`: the determinant of the restriction `f.restrict h` to an invariant
  subspace depends only on the subspace, not on the invariance proof.
- `det_restrict_top`: restricting to the whole space `⊤` does not change the determinant.
- `supEquivOfDisjoint hAB : (A × B) ≃ₗ[F] (A ⊔ B)`: for disjoint subspaces `A`, `B`, the sum
  map `(a, b) ↦ a + b` is a linear equivalence onto `A ⊔ B` (`supEquivOfDisjoint_apply`).
- `det_restrict_sup`: if `A` and `B` are disjoint `f`-invariant subspaces, then
  `det(f | A ⊔ B) = det(f | A) · det(f | B)`. The restriction to `A ⊔ B` is conjugate under
  `supEquivOfDisjoint` to the product map `f|A × f|B`, whose determinant is the product
  (`LinearMap.det_prodMap`).
- `det_restrict_sup_map`: if `φ` is an injective linear map commuting with `f`, `A` is
  `f`-invariant and `A ∩ φ(A) = 0`, then `det(f | A ⊕ φ(A)) = det(f | A)²`. The subspace
  `φ(A)` is invariant, and `φ` restricts to an isomorphism `A ≃ φ(A)` that conjugates `f|A`
  to `f|φ(A)`.
- `det_eq_of_pairing`: let `β : V × W → F` be a bilinear pairing of finite-dimensional
  spaces with trivial left and right kernels, and let `S` on `V` and `S'` on `W` satisfy
  `β(S v, w) = β(v, S' w)`. Then `det S = det S'`. Both kernel conditions give
  `dim V = dim W`, so `w ↦ β(·, w)` is an isomorphism `W ≃ V*`; it conjugates `S'` to the
  dual map of `S`, and a dual map has the same determinant (`LinearMap.det_dualMap`).
