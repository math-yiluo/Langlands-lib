# Isotropic eigenvectors of block diagonal isometries

The module `Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointIsotropic`
proves the first half of one step of the triangularization of a block diagonal
element of a classical dual group: such an element has an eigenvector which is
isotropic and which lies in the class subspace of the first coordinate. The
second half, which makes this eigenvector the first column of a block diagonal
isometry, is in `Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointColumn`.
Together they replace, by an argument with explicit matrices, the use made in
Appendix A.6 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin (arXiv:2410.13504v3,
pp. 151–156) of the fact that an element of the dual Levi subgroup may be
conjugated into a Borel subgroup of it.

All declarations are in the namespace
`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint.AntiForm`. The module
imports `Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointForm`, whose
notation it uses: `Signs d` and `bil S` (the antidiagonal `ε`-symmetric form),
`Iso S M` (isometries), `classSpace c γ` (vectors supported on the coordinates
of class `γ`), `inner` (the coordinates other than the first and the last), and
`Blocks c false M` from
`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointParameter`.

## Eigenvectors in stable subspaces

* `mulVec_single_col`: `M *ᵥ Pi.single a 1` is the column `a` of `M`.
* `exists_eigen_of_stable`: a complex matrix preserving a nonzero subspace `W`
  has an eigenvector in `W`. The proof restricts the matrix to `W` and applies
  `Module.End.exists_eigenvalue`.
* `bilR S v` is the linear form `w ↦ bil S v w` (`bilR_apply`).
* `finrank_inf_ker`: for a linear form `φ`,
  `finrank W ≤ finrank (W ⊓ ker φ) + 1`.
* `eigen_sq`: if `x` is an isometry and `v` an eigenvector with eigenvalue `μ`
  and `bil S v v ≠ 0`, then `μ * μ = 1`.
* `stable_inf_ker`: if `x` is an isometry preserving `W` and `v` is an
  eigenvector with nonzero eigenvalue, then `x` preserves
  `W ⊓ ker (bilR S v)`.
* `isotropic_of_pair`: two eigenvectors `p`, `q` in `W` with the same
  eigenvalue, with `bil S p q = 0` and nonzero values of `bil S p p` and
  `bil S q q`, have a nonzero isotropic linear combination `p + t • q`, which
  is again an eigenvector in `W`: `t` is a square root of
  `-bil S p p / bil S q q` (`IsAlgClosed.isSquare`), `bil S q p = 0` follows
  from `bil_comm`, and `p + t • q ≠ 0` because its pairing with `p` is
  `bil S p p ≠ 0`.
* `exists_isotropic_of_three`: an isometry preserving a subspace `W` with
  `3 ≤ finrank W` has a nonzero isotropic eigenvector in `W`. The proof takes
  an eigenvector `v` in `W`; if it is isotropic this is the answer. Otherwise
  its eigenvalue is `±1` (`eigen_sq`), and the isometry preserves
  `W ⊓ ker (bilR S v)`, of dimension at least two; an eigenvector `u` there is
  either isotropic, or has eigenvalue `±1` too and the isometry preserves
  `W ⊓ ker (bilR S v) ⊓ ker (bilR S u)`, which is nonzero. An eigenvector `z`
  there is isotropic, or its eigenvalue is `±1` as well; then two of the three
  eigenvalues of the mutually orthogonal anisotropic eigenvectors `v`, `u`, `z`
  agree, and `isotropic_of_pair` applied to the corresponding pair gives an
  isotropic eigenvector.

## The isotropic eigenvector

`exists_isotropic_eigen`: let `S : Signs (d + 2)`, let `c : Fin (d + 2) → T`
be classes in an additive group `T` without elements of order two
(`hT : ∀ γ, γ + γ = 0 → γ = 0`) with `c a.rev = -c a`, and let `x` be an
isometry of determinant one with `Blocks c false x`. Then there is a nonzero
`f ∈ classSpace c (c 0)` with `bil S f f = 0` which is an eigenvector of `x`,
and which moreover satisfies `f 0 ≠ 0` whenever `ε ≠ -1`, `c 0 = 0` and no
inner coordinate has class `0`.

The proof distinguishes cases; in all of them `x` preserves
`classSpace c (c 0)` (`mulVec_mem_classSpace`), which contains the first basis
vector.

* `ε = -1`: every vector is isotropic (`bil_comm`), and
  `exists_eigen_of_stable` gives the eigenvector.
* `c 0 ≠ 0`: the form vanishes on `classSpace c (c 0)`
  (`bil_eq_zero_of_classSpace`, since `c 0 = -c 0` is excluded by `hT`), and
  again `exists_eigen_of_stable` applies.
* `ε = 1`, `c 0 = 0` and some inner coordinate `inner b` has class `0`: the
  first, the `inner b` and the last basis vectors lie in
  `classSpace c (c 0)`, which therefore has dimension at least three, and
  `exists_isotropic_of_three` applies.
* `ε = 1`, `c 0 = 0` and no inner coordinate has class `0`: then the
  coordinates of class `0` are exactly the first and the last. The isometry
  condition on the entries of these two rows and columns and the
  determinant identity `det_eq_det_classSub_zero` (the determinant of `x` is
  the determinant of its block of class `0`, here the `2 × 2` block on the
  first and the last coordinate) show that `x 0 0 * x last last = 1` and
  `x last 0 = 0`. Since the entries `x (inner j) 0` vanish by the block
  condition, the first basis vector is an isotropic eigenvector with
  eigenvalue `x 0 0`, and its coordinate at `0` is `1`.
