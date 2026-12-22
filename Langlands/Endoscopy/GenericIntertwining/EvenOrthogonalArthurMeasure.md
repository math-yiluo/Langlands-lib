# Arthur's measures on the same-Levi quotients of quasi-split `SO_{2m+2}` and `O_{2m+2}`

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3, p. 82: the standard splitting of the
quasisplit group determines a Chevalley basis, hence an invariant `F`-valued differential
form of highest degree on the quotient `N_{P'} ∩ N_P \ N_{P'}` of (2.3.7); its absolute value,
with the Haar measure on `F` that is self-dual with respect to `ψ_F`, determines the measure
of the unnormalized intertwining integral `J_{P'|P}`.

H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez, S. W. Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.2, p. 17
(the same measures, for a subgroup `N` of `U` stable under the torus), and §A.3 (the matrix
model of the quasi-split `SO_{2m+2}` with its splitting).

## Contents

The matrix model `EvenOrthogonal.MatrixModel.points m d` is the special orthogonal group of
the Gram matrix `J = gramUnit m d`, with coordinates `0, …, 2m+1`: `J` pairs `x` with
`2m+1-x` off the binary plane `{m, m+1}` (entries `1`) and has the diagonal entries `2` and
`-2d` on it. In the namespace `Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurMeasure`:

- `skew m J A = A - J⁻¹ Aᵀ J`, the projection onto the Lie algebra `{X | Xᵀ J + J X = 0}` of
  a symmetric `J`. For `J = gramUnit m d`, `skew (E_{ab}) = E_{ab} - (c_a / c_b) E_{π b, π a}`,
  with `c = gramCoeff m d` and `π = pairPerm m`.
- `roots m`: the positions `(i, j)` with `i ≠ j` and `i + j + 1 < 2m + 2`, one for each of the
  `2m(m+1)` roots of `SO_{2m+2}` over an algebraic closure. The positions `(i, j)` and
  `(π j, π i)` give the same line, and the inequality keeps exactly one of them; it removes the
  antidiagonal (where `skew` vanishes off the binary plane) and the positions `(m, m+1)`,
  `(m+1, m)` of the binary plane (whose `skew` lies in the Lie algebra of the torus).
- `splitRootVector m r hr q = W (skew_S E_q) W⁻¹`, for `W = wingBasis m r` and the split Gram
  matrix `S = splitGram m` (antidiagonal of ones), with `Wᵀ J W = S` when `r² = d`
  (`wingBasis_transpose_mul_mul`).
- `rootVector m d q = skew_J (E_q)`.
- `binaryFactor m F d q`: `|4d|^{-1/4}` when `q.1` is off the binary plane and `q.2` on it,
  `|4d|^{1/4}` when `q.1` is on it and `q.2` off it, and `1` otherwise, where `|·|` is the
  normalized absolute value `normalizedAbsHom` of the canonical topological data of `F`.

- `rootVectors m F d` and `factors m F d`, indexed by `roots m`: if `d` is a square,
  `splitRootVector m r q` for the square root `r` of `d` chosen by `Classical.choose`, with all
  factors `1`; otherwise `rootVector m d q` with the factors `binaryFactor m F d q`.

In `Langlands.Endoscopy.GenericIntertwining`, for a `p`-adic field `F`, `d ∈ F^×`, a measure
`μF` in `LocalFactor.PadicAbelian.SelfDualHaar` and `Q, Q' : LeviParabolic M`:

- `evenOrthogonalArthurMeasure F m d μF Q Q'`, for `M` a subgroup of `points m d`, and
- `fullOrthogonalArthurMeasure F m d μF Q Q'`, for `M` a subgroup of the full orthogonal group
  `ClassicalTits.Even.fullPoints m d`,

are both `arthurMeasure μF (rootVectors m F d) (factors m F d) Q Q'` (module
`Langlands.Endoscopy.GenericIntertwining.ArthurMeasure`): the product of the factors times the
image of `⊗_α μF` under `t ↦ cosetOf (expMat (∑_α t_α X_α))`, over the roots whose root
groups lie in `Q'.N` and not in `Q.N`. The two groups have the same Lie algebra, the same
splitting and the same unipotent radicals, which lie in `SO_{2m+2}`; only the ambient group,
and with it the quotient `(N_Q ∩ N_{Q'}) \ N_{Q'}` as a type, differs.

## The Chevalley basis of the splitting

Write `r` for a square root of `d` in `F` or in `E = F(√d)`, and `W = wingBasis m r`. Its
columns at `m` and `m + 1` are the isotropic vectors `(e_m ± e_{m+1}/r)/2`, and in the
coordinates of `W` the form is `S`, the antidiagonal of ones. The simple root vectors of the
splitting of AGIKMS §A.3 are, in these coordinates, `skew_S (E_{i,i+1})` for `i < m` and the
fork vector `skew_S (E_{m-1,m+1})`, as in `ClassicalTits.Simple.vector` for the kind
`.even`. The Chevalley basis that extends them is `{skew_S (E_q)}`: all roots of `D_{m+1}`
have the same length and the lattice `O^{2m+2}` of the split form is self-dual. The set
`{± skew_S (E_q)}` is stable under conjugation by the pinned simple reflections
`ClassicalTits.Simple.pinned` of the kind `.even`; this was checked by exact rational matrix
computation for ranks `2` to `5`.

The Whittaker character `whittaker m d ψ` of the matrix model reads the entry `(m-1, m)` at
the last simple root. With `x X_α + x' X_β` (`X_α = W skew_S(E_{m-1,m}) W⁻¹`,
`X_β = W skew_S(E_{m-1,m+1}) W⁻¹`) on the root space of `e_{m-1}`, that entry is `x + x'`, the
value of the generic character of the splitting.

- `d = r²` a square in `F`: the group is split and `splitRootVector` is this Chevalley basis
  in the coordinates of the matrix model. Every standard parabolic of a flag with or without
  wing is block upper triangular in the coordinates of `W` (for flags without wing because `W`
  only mixes the two coordinates of the middle block), so the radicals are products of the
  root groups of these vectors. The other square root `-r` exchanges the two isotropic axes,
  which permutes the basis up to sign, so the choice of `r` does not change the measure.
- `d` not a square: the root spaces of the roots `± e_i ± e_j` (`i, j < m`) are lines over `F`
  spanned by `rootVector m d q`, which equals the Chevalley vector there (`W` is the identity
  off the binary plane). The roots `e_i - e_m` and `e_i + e_m` are exchanged by the Galois
  group, and their `F`-rational root space has the basis `Z_1 = skew_J (E_{i,m})`,
  `Z_2 = skew_J (E_{i,m+1})`. One computes `Z_1 = (X_α + X_β)/2` and
  `Z_2 = (X_α - X_β)/(2r)`, so the top form `X_α^* ∧ X_β^*` takes the value `-1/(2r)` on
  `(Z_1, Z_2)`, of absolute value `|4d|^{-1/2}`. For the negative roots,
  `skew_J (E_{m,i}) = X_γ + X_δ` and `skew_J (E_{m+1,i}) = r (X_γ - X_δ)`, with value `-2r` and
  absolute value `|4d|^{1/2}`. The factors `binaryFactor` are the fourth roots of these on
  each of the two positions. The Galois conjugate of `X_α` is `± X_β`, so the form is defined
  over `F` up to sign. These identities were checked by exact computation in `ℚ(√3)` for
  `m = 2`.

## Conventions

- The measure `μF` is a parameter; nothing here asserts that a self-dual measure exists.
- For pairs `Q, Q'` that are not conjugate to standard parabolics with Levi factor `M`, the
  definition still gives a measure, which carries no meaning.
- For `Q = Q'` no root moves and the measure is the Dirac mass at the unique point of
  `(N_Q ∩ N_Q) \ N_Q`.
- The module defines the measures and proves nothing about them.
