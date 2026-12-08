# Every polynomial weight in the Jacquet integral is reachable

Part of the proof of `KPComplexJacquetContinuationSeminormBoundStatement` (module
`KPComplexJacquetContinuationSeminormBound`). The main result, `reachable_of_mem_polySpace`, is:
for every polynomial function `p` of the coordinates of the upper unipotent group of
`GL_{n+1}(ℂ)` and their conjugates, the constant family `fun _ => p` is `Reachable`. So there are
words `w` and entire functions `c_w` such that, deep enough in the dominant region,
`∫ ē · p · G(w₀⁻¹ n) = ∑_w c_w(s) ∫ ē · (R(w) G)(w₀⁻¹ n)` for every `G` in the principal series of
`kpComplexCharacterFamily k s`. The proof instantiates the abstract induction of
`KPComplexJacquetKazhdanInduction`.

## Holomorphic and antiholomorphic parts of the multiplier

The multiplier `qMul k s X` of `KPComplexJacquetStep` is real-linear in `X`. Its holomorphic and
antiholomorphic parts `½ (qMul X ∓ i qMul (iX))` are traces.

- `kappa j = #{c : c < j} - #{d : j < d}` (as a double sum), and `divTerm_eq`:
  `divTerm X x = ∑_j kappa j · (n X n⁻¹)_{jj}`.
- `muExp k ε j s = s_{rev j} + (r - 1)/2 - rev j ± k_{rev j}/2 - kappa j` (sign `+` for
  `ε = false`), `subdiag` is the matrix with ones on the subdiagonal, `twoPiI = 2πi`, and
  `Amat k ε s = diag(muExp k ε · s) + 2πi · subdiag`.
- `adjSum_vField` (via `vMat_adjacent`): the adjacent coordinates of the field are the
  superdiagonal entries of `n X n⁻¹`. `trace_mul_Amat` expands `tr(B · Amat)`.
- `charDeriv_hol` and `charDeriv_anti` (from `hol_scalar` and `anti_scalar`), together with
  `upperMat_diag` and the homogeneity lemmas `conjMat_smul`, `vField_smul`, `upperMat_smul`,
  `divTerm_smul`, `adjSum_smul`, compute the parts of each term of `qMul`.
- `qMul_hol`: `½ (qMul k s X x - i qMul k s (iX) x) = tr(n X n⁻¹ · Amat k false s)`.
  `qMul_anti`: `½ (qMul k s X x + i qMul k s (iX) x) = tr(conj(n X n⁻¹) · Amat k true s)`.

## The matrices `Q`

`Qmat k ε s = nInv ε · constMat (Amat k ε s) · nHat ε`, a matrix of functions with two
evaluation formulas:

- `evalMat_Qmat_false`: for `ε = false` its value at `x` is `n⁻¹ · Amat k false s · n`, with
  `n = unipMat x`;
- `evalMat_Qmat_true`: for `ε = true` its value is `(conj n⁻¹) · Amat k true s · (conj n)`, where
  only the outer factors are entrywise conjugated. The middle factor `Amat k true s` keeps its
  subdiagonal `+2πi`; conjugating the whole product `n⁻¹ Amat n` would instead give `-2πi`.

- `qMul_hol_single`, `qMul_anti_single`: for the matrix unit `X = E_{bc}`, the two parts of the
  multiplier are the entries `Qmat k ε s c b` (by `trace_single_conj_mul`).
- `isWMat_Qmat`: `Qmat` is `IsWMat 1` (`Amat` is `IsWMat 1`, because of its subdiagonal, and
  `nHat`, `nInv` are `IsWMat 0`).
- `row_Qmat`: from `nHat · Qmat = constMat Amat · nHat`, row `a = a' + 1` reads
  `∑_j nHat a j · Qmat j b = muExp a · nHat a b + 2πi · nHat a' b`.

## The induction

`dTerm ε b c m = ½ (Dm[vField E_{bc}] ± i Dm[vField (i E_{bc})])` is the corresponding part of the
derivative term of `Reachable.step`; `dTerm_mem`: it raises the weight by at most `b - c`.

`kazhdanData k` is the `KazhdanData` whose class is the reachable families, whose admissible
coefficients are the entire functions, with `Q = Qmat`, `μ = muExp`, `c = 2πi` and `D = dTerm`.
Its step combines `Reachable.step` for `X = E_{bc}` and `X = i E_{bc}` with coefficients `½` and
`±½ i`; `qMul_hol_single` and `qMul_anti_single` identify the result as `Qmat c b · m - dTerm m`.

`reachable_of_mem_polySpace` is `KazhdanData.mem_of_mem_polySpace` for `kazhdanData k`.
