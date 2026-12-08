# Cuspidal functions on covers with vanishing Whittaker coefficient

This module proves that a cuspidal function on a cover of `GL_{r+1}(𝔸_K)` whose Whittaker
coefficient vanishes is zero. This is the argument of Piatetski-Shapiro and Shalika for the
nonvanishing of the Whittaker coefficients of cusp forms. Kazhdan and Patterson use it for the
metaplectic covers in the proof of Theorem II.2.5 of *Metaplectic forms* (Publ. Math. IHÉS 59,
1984). The Lean statements and proofs are this module's own. All results are proved; the only
standing hypothesis is `CompactSpace (AdeleQuotient K)`.

## Main theorem

`CompatibleBorelLift.eq_zero_of_borelWhittakerCoefficient_eq_zero`. Let `E` be a group with a
topology for which multiplication is continuous, `p : E →* GL_{r+1}(𝔸_K)`, `s` a lift of `GL_{r+1}(K)`,
`U` a family of lifts of the block unipotent radicals (`UnipotentLiftFamily p s`), and `L` a
compatible lift of `N(𝔸_K)` (`CompatibleBorelLift U`, module `Columns`). Let `H` be a subgroup of
`E` containing `L(N(𝔸_K))` and `s(γ)` for every rational `γ` with `IsMir r γ` (identity in the
last row). Let `ψ` be a continuous character of `𝔸_K`, trivial on `K` and not identically `1`.
Let `φ : E → ℂ` be continuous and left invariant under `s(GL_{r+1}(K))`. Suppose that for all
`a, b > 0` with `a + b = r + 1` and all `e ∈ H`, the constant term along the lifted radical of
shape `(a, b)` vanishes:

```text
∫_{Mat_{a×b}(𝔸_K/K)} constantTermIntegrand (U.lift h) φ e X dX = 0,
```

for the Haar probability measure `matrixQuotientHaar K a b`. This is the integral of the Library's
`constantTerm`. If moreover `borelWhittakerCoefficient U ψ φ` vanishes on `H`, then `φ` vanishes
on `H`.

Taking `H = E` gives the global statement. The subgroup `H` allows the hypotheses to be checked
only at some points, for instance on the preimage of a subgroup of `GL_{r+1}(𝔸_K)`, as long as it
contains the lifted upper unitriangular and rational mirabolic matrices.

## Characters of `𝔸_K / K`

`exists_eq_adelicCharacter_mul`: every continuous character `ψ` of `𝔸_K` trivial on `K` has the
form `x ↦ ψ_K(a₀ x)` with `a₀ ∈ K`, where `ψ_K = adelicCharacter K`. By Fourier uniqueness on
`𝔸_K / K` (`eq_zero_of_fourierCoeff_eq_zero`) some Fourier coefficient `ψ̂(a₀)` is nonzero.
Translation invariance of the Haar integral then gives `ψ(t) conj(ψ_K(a₀ t)) = 1` for all `t`.
`exists_eq_adelicCharacter_mul_ne_zero` adds `a₀ ≠ 0` when `ψ` is nontrivial.

## Matrix identities

- `blkUnit_eq_mul_colUnit`: a block element whose first column is `col` is the product of the
  block element with column `col` cleared and the column element of column `col`.
- `isUpperColId_blkUnit_updateCol`: that cleared block element is the identity in the columns
  `≤ col`.
- `superSum_blkUnit`: a block element has no superdiagonal entries in the rows `≥ c`.
- `truncCols_eq_self`: truncation to the columns `≤ r` does nothing.
- `exists_blockPart_eq`: every rational block matrix is the block part of a rational coordinate
  vector.

## Block averages are column coefficients

`borelWhittakerCoefficient U ψ φ` (module `KPThetaWhittakerStatement`) applies the twisted block
averages `blockWhittakerAverage (U.lift …) ψ` along the shapes `(r + 1 - k, k)`, for
`k = 0, 1, …, r` in this order. Write `ψ = ψ_K(a₀ ·)`.

- `blockWhittakerAverage_zero`: the average of shape `(r + 1, 0)` is the identity.
- `Equivariant.blkLift_mul`: under `L.Equivariant a₀ (c + 1) F`, a translate by a block element
  over the columns `≥ c + 1` equals the translate by its column `c + 1`
  (`blkUnit_eq_mul_colUnit`; the remaining factor contributes `ψ(0) = 1`).
- `blockWhittakerAverage_eq_colCoeff`: let `a + b = r + 1` with `a, b > 0`, and let `F` be
  continuous with `RationalMirInvariant s a F` and `L.Equivariant a₀ a F`. Then the block average
  of `F` of shape `(a, b)` is `L.colCoeff a₀ (a - 1) F`. By the previous point the integrand on
  `Mat_{a×b}(𝔸_K/K)` depends only on column `a`. Its entry in row `a - 1` carries the twist
  `conj ψ(X_{a-1,0})`, which is the character of the column coefficient. The integral over
  matrices is then an integral over `(𝔸_K/K)^{(r+1)×(r+1)}`
  (`integral_comp_surjective` with `blockPartHom`) and then over one column (`torusIntegral_comp`
  with `colProj`).

## The induction

`LevelProps L a₀ H c F` bundles the level-`c` properties of `Columns`: continuity,
`RationalMirInvariant s c`, `L.BlockVanishing H c` and `L.Equivariant a₀ c`.

- `LevelProps.colCoeff`: if `L(N(𝔸_K)) ⊆ H` and `c < r`, the column coefficient carries the
  properties of level `c + 1` to level `c`. It uses continuity and the three preservation steps
  of `Columns` (rational mirabolic invariance, block vanishing and equivariance); the fourth
  step, `eq_zero_of_colCoeff_eq_zero`, is used in the downward induction below.
- `torusIntegral_blkLift_eq_constantTerm`: for a continuous `s`-invariant `φ`, the integral
  of `X ↦ φ(blkLift m r X · e)` over `(𝔸_K/K)^{(r+1)×(r+1)}` is the constant-term integral of
  shape `(m, r + 1 - m)` at `e`.
- `levelProps_top`: a continuous `s`-invariant `φ` whose constant terms vanish on `H` has the
  properties of level `r`. The transformation law at level `r` is trivial: an element `u` with
  `IsUpperColId r u` is `1`, and `superSum r u = 0`.
- `foldl_take_succ`: the partial folds of a left fold satisfy
  `foldl f b (l.take (j+1)) = f (foldl f b (l.take j)) l[j]`.

Proof of the main theorem. Let `G j` be the fold over the first `j` shapes, so `G 1 = φ`
(`blockWhittakerAverage_zero`) and `G (r + 1) = borelWhittakerCoefficient U ψ φ`. Upward
induction gives `LevelProps (r + 1 - j) (G j)` and `G (j + 1) = colCoeff (r - j) (G j)` for
`1 ≤ j ≤ r`. This uses `levelProps_top`, `blockWhittakerAverage_eq_colCoeff` with
`(a, b) = (r + 1 - j, j)`, and `LevelProps.colCoeff`. Downward induction with
`eq_zero_of_colCoeff_eq_zero` (module `Columns`) shows that if `G (j + 1)` vanishes on `H`, so
does `G j`. Hence `φ = G 1` vanishes on `H`.
