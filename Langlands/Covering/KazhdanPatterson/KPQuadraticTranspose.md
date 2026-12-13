# Factoring the simple Whittaker transpose in degree two

`Quadratic.transpose_factor` proves that the images of all torus evaluations under the simple Whittaker transpose factor through one endomorphism $M$ of the inducing space of complex rank at most one. The argument applies to the double cover of $\mathrm{GL}_2$ in characteristic zero, with either quadratic Hilbert pairing. It uses the cutoff identity of `KPWhittakerSimpleTranspose` and the exceptional root power character.

For an evaluation at $b$ and an inducing vector $v$, the transpose identity holds for all compact open subgroups containing a prescribed compact open subgroup $B$ of the Whittaker group. Let $E$ be the sum of the first superdiagonal entries after projection. This is a continuous homomorphism to the additive field and satisfies $E(u(a))=a$ for the simple root subgroup. Use `Quadratic.cutoff` with the compact set $E(B)$. For the resulting additive subgroup $S$, `root_cutoff` takes a compact open subgroup containing $B\cup u(S)$ and intersects it with $E^{-1}(S)$. The intersection still contains $B$ and its simple root preimage is exactly $S$.

Write $\gamma_t$ for `kpSimpleGaussTorus`, $\rho$ for the inducing action and $b'$ for `torusPermutationConj` applied to $b$. By `kpSimpleShellUnits_eq` the shell function $f$ satisfies
\[
 |t|f(t)=\ell(t)=\operatorname{ev}_{b'}(\rho(\gamma_t)v).
\]
The action formula `representation_kpSimpleGaussTorus_pow_mul` and exceptionality give $\ell(y^2t)=|y|^{-1}\ell(t)$. The cutoff integral is therefore a common scalar times $\operatorname{ev}_{b'}(Mv)$, where
\[
 M=\sum_q G(a_q)\rho(\gamma_{a_q^{-1}}).
\]
The weights from `exists_gauss` satisfy the product and square laws required by `kpQuadraticGauss_finrank_le_one`. This bounds the rank of the same $M$ for every $b$ and $v$.
