# Holomorphic functions on open subsets of a complex normed space

Module `Langlands.Analysis.SeveralComplex.CartanCube.StdHol`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

The function sheaf of holomorphic functions on a complex normed space `E`, and the Cousin and
splitting properties of module `AnalyticCut` restated for finite families and square matrices of
its sections.

## Results

- `HolStructure.evalAlg 𝒪 x`: evaluation at a point `x ∈ V` of the functions of `𝒪` on `V`, as a
  `ℂ`-algebra map, compatible with restriction (`evalAlg_resAlg`); `ext_eval` and
  `matrix_ext_eval`: functions, and matrices of functions, are determined by their values at all
  points; `map_resAlg_map_evalAlg`.
- `extFun U f`: extension by zero of `f : U → ℂ` to `E` (`extFun_of_mem`, `extFun_coe`).
- `stdHol E : HolStructure E`: over an open `U`, the functions whose extension by zero is
  complex differentiable on `U` (`stdHolSub`, `stdHol_mem_iff`, `differentiableOn_extFun`,
  `extFun_eq_evalAlg`); `ofFun U g` is the section given by a function `g : E → ℂ` complex
  differentiable on `U` (`ofFun_apply`, `evalAlg_ofFun`).
- Vector and matrix forms: `vecFun`/`vecOfFun` pass between finite families of sections over `U`
  and maps `E → (κ → ℂ)` complex differentiable on `U` (`differentiableOn_vecFun`); `matCLE`
  identifies square matrices with the operator norm with arrays, for any finite index type. The
  matrices form a complex Banach algebra; when the index type is nonempty, `‖1‖ = 1` (as used in
  `SplitPair.sections`, which assumes `Nonempty n`), while for an empty index type the identity
  matrix is zero and has norm zero; `matFun`/`matOfFun` pass between square matrices of sections over `U` and maps
  into that algebra complex differentiable on `U` (`differentiableOn_matFun`, `matFun_eq_map`,
  `differentiableOn_entry`, `map_evalAlg_matOfFun`).
- `CousinPair.sections`: if `CousinPair X' X''`, `W` is open with `X' ∩ X'' ⊆ W` and
  `f : κ → (stdHol E).sec W` is a finite family, then there are open `U' ⊇ X'`, `U'' ⊇ X''` with
  `U' ⊓ U'' ≤ W` and families `f'` over `U'`, `f''` over `U''` with `f i = f' i - f'' i` on
  `U' ⊓ U''` for all `i`.
- `CousinPair.matrices`: the same for a square matrix `A` of sections over `W`:
  `A = A' - A''` on `U' ⊓ U''`.
- `SplitPair.sections`: if `SplitPair X' X''`, `W` is open with `X' ∩ X'' ⊆ W`, and `A`, `B` are
  `n × n` matrices of sections over `W` (`n` finite and nonempty), then there are open
  `U' ⊇ X'`, `U'' ⊇ X''` with `U' ⊓ U'' ≤ W`, a matrix `B'` and an invertible matrix `E''` (with
  inverse `E''i`) of sections over `U''`, and an invertible matrix `E'` (with inverse `E'i`) of
  sections over `U'`, such that `1 + A (B' - B) = E' E''` on `U' ⊓ U''`.

## Proofs

`stdHol E` is a `HolStructure`: sums, products and constants of complex differentiable maps are
complex differentiable, restriction is handled through the extension by zero, and complex
differentiability on an open set is a local property. `CousinPair.sections` applies `CousinPair`
with `V = κ → ℂ` to the vector-valued function `vecFun` and converts the result back with
`vecOfFun`. `CousinPair.matrices` applies `CousinPair.sections` to the finite family of entries,
indexed by `n × n`, and reassembles the matrices with `Matrix.of`. `SplitPair.sections` applies
`SplitPair` with `𝔄` the matrix algebra with the operator norm to the matrix-valued functions
`matFun`, and converts the results back with `matOfFun`; identities between sections are checked pointwise
(`ext_eval`, `matrix_ext_eval`). Invertibility of the values of `E'` and `E''` gives the
inverse matrices pointwise as `Ring.inverse`, which is complex differentiable at units of a
complete normed algebra (`DifferentiableOn.inverse`).
