# Moving roots of `SO_{2m+2}` and `O_{2m+2}` and the binary pairing

The module `Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalMovingRoots` concerns the
case of a nonsquare `d` over a field of characteristic different from two. It proves that the set
`ArthurMeasure.movingRoots F X N_Q N_{Q'}` of the rational root vectors
`X_q = rootVector m d q` is closed under the involution `rootPairOn` of `roots m`. Here `Q`,
`Q'` are two parabolic decompositions with the same Levi factor `M`, where `M` contains a
rotation of the anisotropic binary plane. The module also shows that such rotations lie in
the Levi factors of all standard parabolics of `O_{2m+2}` and of `SO_{2m+2}`.

`movingRoots F X N N'` is the set of positions `q` whose root group `t ↦ exp (t X_q)` lies in
`N'` but not entirely in `N`. Together with
`EvenOrthogonalArthurMeasure.exists_rootVectors_conj_full` (module
`EvenOrthogonalRootConjugation`), the closure result lets one apply the product form of the
conjugation lemma for Arthur's measures. That lemma takes the product over `movingRoots`.

## Main results

The following results are in `Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurMeasure`.
For the Gram matrix, root vectors and Levi subgroups, `F` is a field with `2 ≠ 0`
(`[NeZero (2 : F)]`) and `d ∈ Fˣ`.

- `rot d α β` is the matrix `[[α, d β], [β, α]]` on the coordinates `mid m`, `mid' m` of the
  binary plane and the identity elsewhere. `rotGL d α β h` is the same matrix as an invertible
  matrix, for `h : α² - d β² = 1`, with inverse `rot d α (-β)` (`rot_mul_rot`).
  `rot_isometry`: it preserves `gramUnit m d`.
- `movingRoots_rootPair`: let `G` be a group of invertible matrices and `M ≤ G`. Suppose
  `u ∈ M` has matrix `rot d α β`, with `α² - d β² = 1` and `β ≠ 0`. Then for all
  `Q, Q' : LeviParabolic M`, if `q` lies in `movingRoots F (fun q => rootVector m d q.1) Q.N Q'.N`,
  so does `rootPairOn q`.
- `rot_mem_fullM`, `exists_rot_mem_fullM`: if `d` is not a square, every `rotGL d α β h` lies
  in `ClassicalTits.Even.fullPoints m d` and in the Levi factor `fullM s` of every standard
  flag `s`. Take `α = (1 + d) / (1 - d)` and `β = 2 / (1 - d)`. The denominator is nonzero
  because `d` is a nonsquare, and `2 ≠ 0` gives `β ≠ 0`.
- `rot_eq_transvection`, `det_rot`: for `β ≠ 0` and `α² - d β² = 1`,
  `rot d α β = (1 + x E_{mid, mid'}) (1 + β E_{mid', mid}) (1 + x E_{mid, mid'})` with
  `x = (α - 1) / β`, so `det (rot d α β) = 1`.
- For nonsquare `d`, `rot_mem_specialLevi` places a rotation with `β ≠ 0` and
  `α² - d β² = 1` in `EvenOrthogonal.MatrixModel.points m d` and the block Levi subgroup
  in the basis of each standard flag `s`.
- For a p-adic field `F` and nonsquare `d`, `exists_rot_mem_standardM` uses the displayed
  choice of `α` and `β` to exhibit such a rotation in the Levi factor of
  `EvenOrthogonal.MatrixModel.standardParabolic F s` for each `s`.

Namespace `Langlands.Endoscopy.GenericIntertwining.ArthurMeasure`:

- `expMat_add_of_mul_eq_zero`: if `A B = B A = 0`, then
  `expMat (A + B) = expMat A · expMat B`.
- `matrixIn_expMat_of_conj`: let `u` normalize a subgroup `H`, and let `X, Y` satisfy
  `X Y = Y X = 0` and `u X u⁻¹ = a X + b Y` with `b ≠ 0`. If `exp (t X) ∈ H` for all `t`,
  then `exp (t Y) ∈ H` for all `t`.

## Proofs

**`matrixIn_expMat_of_conj`.** Let `s = t / b`. Then
`u exp (s X) u⁻¹ = exp (s a X + t Y) = exp (s a X) · exp (t Y)`. The left side and
`exp (s a X)` both lie in `H`, so `exp (t Y)` does too.

**`movingRoots_rootPair`.** If neither coordinate of `q` is in the binary plane, then
`rootPairOn q = q` and there is nothing to prove. Otherwise:

- Conjugation by the rotation mixes the root vectors at `q` and at `rootPair q`:
  `u X_q u⁻¹ = α X_q + b X_{rootPair q}` with `b ≠ 0`, and symmetrically
  (`rot_conj_single`, `rot_conj_rootVector`).
- The two root vectors multiply to zero in both orders (`rootVector_mul_rootPair`).
- `u ∈ M` normalizes `N_Q` and `N_{Q'}`.

Applying `matrixIn_expMat_of_conj` once in each direction shows two things. The root group
of `rootPair q` lies in `N_{Q'}`. If it lay entirely in `N_Q`, so would the root group of `q`.

**`rotGL_mem_levi`.** For a flag without wing, `basis t = 1`, and the two binary coordinates
carry the same label of `cutLabel` (`cutLabel_widen_mid`, `cutLabel_widen_mid'`). So the
entries of `rot d α β` vanish between coordinates with different labels, which is the
membership condition `SelfDualBlocks.mem_leviSubgroup_iff`. When `d` is not a square, no
standard flag has a wing (`wing_eq_none_of_not_sq`, `stableFlag_wing_eq_none`).

**`rot_eq_transvection`.** Expand the product. `E_{mid, mid'}² = 0`, so the product is
`1 + 2x E_{mid, mid'} + β E_{mid', mid} + xβ (E_{mid, mid} + E_{mid', mid'}) + xβx E_{mid, mid'}`.
Compare entries using `xβ = α - 1` and `2x + xβx = dβ`; the second follows from
`α² - dβ² = 1` after cancelling `β`. The determinant is then `1` by
`Matrix.det_transvection_of_ne`.
