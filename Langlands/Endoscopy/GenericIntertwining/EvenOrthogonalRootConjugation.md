# Root vectors of `SO_{2m+2}` under Tits-pinned Weyl elements

The module `Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalRootConjugation` proves that
an isometry of the quadratic form `gramUnit m d` over a p-adic field `F` whose matrix, read in
the split coordinates of a square root of `d`, is the Tits matrix of a signed permutation
permutes the root vectors `EvenOrthogonalArthurMeasure.rootVectors m F d` up to unit scalars,
and that the factors `EvenOrthogonalArthurMeasure.factors m F d` are compatible with this
permutation. This is the input that the product form of the conjugation lemma for Arthur's
measures (`Langlands.Endoscopy.GenericIntertwining.arthurMeasure_lintegral_conj_of_prod`) asks for.

All declarations are in the namespace
`Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurMeasure`.

## Main results

Let `K` be a field of characteristic zero over `F`, `r ∈ K` with `r² = d`, and `a` a signed
permutation of `m + 1` letters. In each result below the conclusion is: there are a
bijection `σ` of `roots m` and units `ε : roots m → Fˣ` with

- `W X_q W⁻¹ = ε_q • X_{σ q}` for every `q`, where `W` is the matrix of `g` and
  `X = rootVectors m F d`;
- for every finite set `S` of positions that is closed under `rootPairOn` when `d` is not a
  square in `F`,
  `∏_{q ∈ S} c_q · |ε_q|⁻¹ = ∏_{q ∈ S} c_{σ q}`, where `c = factors m F d` and `|·|` is the
  normalized absolute value of `F` (`normalizedAbsUnits` of
  `PadicField.canonicalTopologicalData F`).

The results are:

- `exists_rootVectors_conj_of_read`: for an invertible matrix `g` over `F` with
  `gᵀ J g = J` (`J = gramUnit m d`) and `g W_r = W_r N_a` over `K`, where
  `W_r = splitting m d r hr` and `N_a = Chart.N K a`.
- `exists_rootVectors_conj_full`: for `g ∈ ClassicalTits.Even.fullPoints m d` (the full
  orthogonal group `O_{2m+2}`) with `(fullFrame m d r hr).read g = ClassicalTits.matrix .even K a`.
- `exists_rootVectors_conj_special`: for `g ∈ EvenOrthogonal.MatrixModel.points m d` (the
  special orthogonal group `SO_{2m+2}`) with
  `(frame m d r hr).read g = ClassicalTits.matrix .even K a`.

The last two follow from the first: `map_mul_splitting_of_read` turns the frame relation into
`g W_r = W_r N_a`, and membership in either group gives `gᵀ J g = J`.

## Proof

### Monomial isometries act on the images of matrix units under `skew`

For a symmetric invertible Gram matrix `J`, the operation `skew J A = A - J⁻¹ Aᵀ J`
takes values in the orthogonal Lie algebra. On that algebra `J⁻¹ Aᵀ J = -A`, so
`skew J A = 2A`. Over the fields of characteristic zero here, dividing by two would
give a projection. The root vectors use `skew` without this division.

- `conj_skew`: an isometry `W` from `J₀` to `J` carries `skew J₀` to `skew J`.
- `skew_monomial_single`, `skew_monomial_partner`: for a monomial Gram matrix
  `J = monomial p γ` with `p` an involution and `γ` constant on the orbits of `p`, the
  images under `skew J` of the matrix units at `(u, v)` and at the partner `(p v, p u)` are
  proportional.
- `IsRootPairing m p` says that `p` matches the positions `roots m`:
  - `p` is an involution;
  - the partner of a position of `roots m` is not in `roots m`;
  - a position or its partner lies in `roots m` exactly when its coordinates are distinct,
    not paired by `p`, and not both fixed by `p`.

  It holds for the reversal `Fin.revPerm` (the split Gram matrix, `isRootPairing_rev`) and for
  `pairPerm m` (the Gram matrix `gramUnit m d`, `isRootPairing_pair`).
- `perm_comm_of_isometry`: a monomial isometry `monomial π c` of `monomial p γ` satisfies
  `π ∘ p = p ∘ π`.
- `monomial_conj_skew_root` assumes `IsRootPairing m p` and that `γ` is constant on the
  orbits of `p`. The isometry carries `skew J (E_q)` at `q = (u, v) ∈ roots m` to
  `rootScalar` times `skew J (E_{rootEquiv q})`. The new position is whichever of
  `(π u, π v)` and its partner lies in `roots m`.

### The split case

Suppose `d = w²` with `w ∈ F`. Then `r` is the image of `w` or of `-w`. If `w` maps to `r`,
then `W_w⁻¹ g W_w = N_a` over `F` (`split_conj_eq`). If `-w` maps to `r`, the conjugate is
`swapMatrix · N_a · swapMatrix⁻¹`, because `W_{-w}` is `W_w` with the binary coordinates
exchanged (`wingBasis_neg`). In both cases `W_w⁻¹ g W_w` is a monomial matrix whose
nonzero entries square to `1` (`split_isSignedMonomial`). The lemma
`split_rootVector_conj` then shows that `g` permutes the root vectors
`splitRootVector m w` with scalars `±1`. The factors are all `1` and `|±1| = 1` (`v_unit_sq`),
so the product identity holds for every `S`.

### The nonsplit case

If `d` is not a square in `F`, `nonsplit_isBinaryMonomial` shows that `g` is a signed monomial
matrix whose permutation fixes the two coordinates `mid m`, `mid' m` of the binary plane
(`IsBinaryMonomial`).

- If `a` fixes the last letter without a sign change, `g = N_a`.
- If `a` fixes the last letter with a sign change, `ε g = N_{a'}`, where `ε = epsMonomial`
  is the reflection of the binary plane and `a' = swapLast ∘ a`.
- If `a` moves the last letter, compare the columns `mid` and `mid'` of `g W_r = W_r N_a`
  at the row `x = Q_a(mid)`, which lies off the binary plane (`wing_col_sub`). This gives
  `g_{x, mid'} = r · coeff_a(mid)` with `coeff_a(mid) ∈ F` nonzero. Then
  `r = g_{x, mid'} / coeff_a(mid)` lies in `F`, so `d` is a square, a contradiction.

For such a `g`:

- `nonsplit_rootVector_conj`: `g` permutes the rational root vectors `rootVector m d q` with
  the scalars `rootScalar`.
- `root_ratio`: for each position, the factor `binaryFactor` of `q` times `|ε_q|⁻¹` equals
  the factor of `σ q` times a correction `binRatio q`. Here
  `binaryFactor q = binWeight q.1 / binWeight q.2` (`binaryFactor_eq`), with
  `binWeight = |4d|^{1/4}` on the binary plane and `1` elsewhere.
- `binRatio_pair`: the corrections of `q` and of `rootPairOn q` multiply to `1`, because
  `binPhi (mid m) · binPhi (mid' m) = 1` (`binPhi_mul`).
- `binRatio_of_fixed`: the correction is `1` at a fixed point of `rootPairOn`.

`rootPair` exchanges the binary coordinate of a position. So over a set `S` closed under
`rootPairOn`, the corrections multiply to `1` (`prod_binRatio`, by `Finset.prod_involution`).
This gives the product identity (`prod_binWeight`).

In the nonsplit case the module states the identity only for products over sets closed under
`rootPairOn`, not position by position.
