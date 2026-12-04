# Root elements in Matsumoto's extension

The module `Langlands.Covering.KazhdanPatterson.MatsumotoLifts` lifts the root elements of
`GL_{m+1}(F)` to the extension group `MSet.ext c m` and verifies the hypotheses of the lifting
theorem `TypeALifting.satisfiesSteinbergRelations`.

* `satisfiesSteinbergRelations_map`: a homomorphic image of a family satisfying the Steinberg
  relations satisfies them; hence `rootGL α t = toGL (typeARootPoint α t)` does (`rootGL_rel`).
* `rootLift c α t`: for a positive root `(a, b)`, `a < b`, the left multiplication `muE` by the
  upper unipotent matrix `e_{ab}(t)`; for a negative root, the conjugate of `muE (e_{ba}(t'))` by a
  lift `swapLift` of a monomial matrix with permutation `(a b)`, with `t'` rescaled so that the
  image is `e_{ab}(t)` (`monomial_mul_transvectionUnit`).
* `psi_rootLift` (the lifts map to the root matrices), `rootLift_add` (additivity),
  `rootLift_central` (the kernel of `psi` is central) and `rootLift_torus` (conjugation by
  `lamE ⟨δ, 0⟩` rescales `rootLift α t` by `δ_a δ_b⁻¹`). For negative roots this uses that
  `swapLift⁻¹ · lamE k · swapLift` maps to a diagonal matrix and hence is a `lamE k'`
  (`swapLift_conj_lamE`).
* `rootLift_liftData`: the data `TypeALifting.LiftData (psi c m) rootGL (rootLift c)`.

Milnor obtains the homomorphism from the Steinberg group through the universal central
extension of `SL(F)` (J. Milnor, *Introduction to Algebraic K-Theory* (1971), proof of
Theorem 11.1, printed p. 121, PDF p. 125, source ID
`milnor-1971-introduction-algebraic-k-theory`, SHA-256
`cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`). Here the root elements
are lifted explicitly and the relations are verified by the argument of R. Steinberg,
*Lectures on Chevalley Groups* (2016), Chapter 7, proof of Theorem 10, printed pp. 50–51
(PDF pp. 63–64), source ID `steinberg-2016-lectures-chevalley-groups`, SHA-256
`e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`.
