# Monomial bounded parameters of symplectic and odd orthogonal groups

`Langlands.Endoscopy.Real.TemperedParameter.Monomial` constructs bounded L-parameters of $Sp_{2n}(\mathbb R)$ and split $SO_{2n+1}$ (the families `StandardClassical.bc b m`, $n = m+1$, of `Langlands.Endoscopy.Real.StandardClassical`) from explicit monomial data. The underlying fact is classical: the irreducible continuous semisimple representations of $W_{\mathbb R}$ have dimension one or two, so in a suitable basis a bounded parameter sends $z\in\mathbb C^\times$ to a diagonal matrix of unitary characters and $j$ to a monomial matrix. The module constructs the parameter from such data and proves that it is a bounded parameter in the sense of `StandardParameter` (`Langlands.Endoscopy.Real.TemperedParameter.Family`). It does not prove that every bounded parameter is conjugate to one of this form.

## Matrix lemmas (`Monomial`)

- `diag t` is the invertible diagonal matrix of `t : Fin N → ℂˣ` (a monoid homomorphism); `diag_val` computes its matrix.
- `mono σ d` is the monomial matrix $e_k\mapsto d_k e_{\sigma k}$, with entries `if i = σ k then d k else 0`. `mono_mul` multiplies two of them, `mono_one` identifies `mono 1 e` with a diagonal matrix, and `monoGL σ d` is the invertible matrix with inverse `mono σ⁻¹ (d ∘ σ⁻¹)⁻¹`.
- `monoGL_mul_diag`: if $t'_{\sigma k} = t_k$ then `monoGL σ d * diag t = diag t' * monoGL σ d`. `monoGL_sq`: for an involution $\sigma$, $(\mathrm{monoGL}\,\sigma\,d)^2 = \mathrm{diag}(d_{\sigma k}d_k)$.
- `mono_transpose_mul_mul` and `diag_transpose_mul_mul` compute the entries of $M^{\mathsf T} J M$ for $M$ monomial or diagonal: $d_a J_{\sigma a,\sigma b} d_b$ and $t_a J_{ab} t_b$.
- `torus` is the diagonal embedding of $(S^1)^N$, and `continuous_torus` proves it continuous; its range is compact.

## Monomial data

The dual group `SplitBC.dual b n` is realized on `Fin (SplitBC.size (SplitBC.opposite b) n)` as the matrices preserving the antidiagonal form `SplitBC.gram (SplitBC.opposite b) n ℂ` (with determinant one when the dual is $SO_{2n+1}$, i.e. `SplitBC.opposite b = .oddSO`). The form pairs the coordinate $i$ only with $i^{\mathrm{rev}}$ (`gram_apply`).

A `MonomialDatum b n` consists of

- `χ i : ComplexWeil →ₜ* ℂˣ`, a continuous character of $\mathbb C^\times$ on the $i$-th coordinate line, with `unit` ($|\chi_i(z)| = 1$) and `dual` ($\chi_{i^{\mathrm{rev}}} = \chi_i^{-1}$);
- an involutive permutation `σ` (`invol`) commuting with $i\mapsto i^{\mathrm{rev}}$ (`rev`), with `conj` ($\chi_{\sigma i}(\bar z) = \chi_i(z)$);
- scalars `d i : ℂˣ` with `sq` ($d_{\sigma i}d_i = \chi_i(-1)$) and `form` ($d_i d_{i^{\mathrm{rev}}} B_{\sigma i,(\sigma i)^{\mathrm{rev}}} = B_{i,i^{\mathrm{rev}}}$ for the Gram matrix $B$);
- `det`: when the dual group is $SO_{2n+1}$, $\prod_i\chi_i = 1$ and $\operatorname{sign}(\sigma)\prod_i d_i = 1$.

## The parameter

- `complex` is $z\mapsto\mathrm{diag}(\chi_i(z))$ (`complex_val`), and `jImage` is `monoGL σ d`.
- `jImage_conj` ($J\,\mathrm{complex}(z) = \mathrm{complex}(\bar z)\,J$, from `conj` and `monoGL_mul_diag`) and `jImage_sq` ($J^2 = \mathrm{complex}(-1)$, from `invol`, `sq` and `monoGL_sq`) are the hypotheses of `weilLift`, which gives `toGL : RealWeil →* ComplexGL _`; `toGL_ofComplex` evaluates it on $\mathbb C^\times$.
- `det_mem` reduces membership in `SplitBC.dual b n` to preservation of the Gram matrix and, for the dual $SO_{2n+1}$, determinant one. `complex_mem` uses `diag_transpose_mul_mul`, `gram_apply` and `dual`; `jImage_mem` uses `mono_transpose_mul_mul`, `gram_apply`, `rev` and `form`, and for the determinant `mono_eq` (`mono σ d` is the transposed permutation matrix times the diagonal matrix of `d`, so its determinant is $\operatorname{sign}(\sigma)\prod d_i$). Hence `toGL_mem`, and `toDual` is the corestriction to the dual group.
- `isL`: semisimplicity follows from `semisimpleOnWeil_of_complex` since the image of $\mathbb C^\times$ is diagonal (`BaseChange.isSemisimple_toLin'_diagonal`); continuity from `continuous_of_complex` and the continuity of the characters; the algebraicity clause holds with constant polynomials.
- `bounded`: by `boundedOnWeil_of_complex` it suffices that the image of $\mathbb C^\times$ lies in the compact range of `torus`, which is `unit`.
- For $n = m+1$, `toSection` is the section $w\mapsto(\mathrm{toDual}(w), w)$ of ${}^LG$ for `StandardClassical.bc b m`; `image_toSection` identifies its standard image with `toGL`, and `toParameter : StandardParameter (.bc b m)` is the resulting bounded parameter.
