# Normalized factors across the mixed step

`mixedExpansion` proves `MixedExpansionStatement` (module `MixedExpansion`): from a term `M : MixedGamma.Models X C D'` it builds a `MixedGamma.Expansion X C D'` whose mixed block is `M.k`, `M.A`. The computation parallels the one for the expansions of case (a) stated in `JacquetExpansionStatement`. Two points are new: the smaller numerator is evaluated through explicit presentations of $\psi_0'$ and $\varphi_{\pi_0'}$, and the field `cross` is evaluated as well.

## Spectra and segment factors

`line_spectral` applies `WeilSpectrumStatement` to `M.line`, separately in the two cases of the lift. This gives unit modulus, inversion symmetry and the multiplicity of the eigenvalue $1$ for the spectrum $Z$ of `M.source` on the line $\rho_1$. Unit modulus excludes zero, so `JacquetBlockStatement` applies to $Z$ with $q$ the residue cardinality, $q>1$. The segment factor of the expansion is

$$P = \texttt{scale}\ r\ (\texttt{initialBlock}\ q\ Z\ n),\qquad n = \texttt{X.D.b},$$

for a nowhere vanishing function $r$ chosen below. `regular_scale` and `segment_scale` transfer the nonvanishing and the raw quotient of `JacquetBlockStatement` to $P$. In the rest of the proof the identities hold pointwise, and `JacquetBlockStatement` is used only through its evaluation `center` of a string of `initialBlock` as an `initialString`.

## Products over the multisets

Put $k=(t-d)/2$, so $t=d+2k$, and let $U$ be the `initialNumerator` over $\varphi_0$ minus `removedA ρ d t m` ($m-1$ copies of $(\rho_1,d)$ and one $(\rho_1,t)$).

* `original_prod`: the `initialNumerator` over $\varphi_0$ is $U\cdot S_d^{\,m-1}S_t$, where $S_l$ is the `initialString` of length $l$ on the line $\rho_1$. It uses `removedA_le` to write $\varphi_0$ as the common part plus the removed blocks.
* `smaller_prod`: the `initialDenominator` over `initialStrings (base C) + mixedStrings ρ (d-1)` is $U\cdot S_{d-2}^{\,m-2}\cdot\texttt{segments}(\texttt{initialBlock},0,d-1,2)$. Two facts go into it. `denominator_strings` says that the denominator product over `initialStrings φ` is the numerator product over `φ`; `block_strings` proves it one block at a time by reversing the order of the twists (`prod_reflect`). `denominator_mixed` says that the denominator product over `mixedStrings a l` is the product of the $l$ segments of length two.
* `ordinary_prod`: the `initialDenominator` over `extendC C Δ` is the one over $\Delta$ times `pair (d-1) 1 ^ (m-2)` and `pair (d-1+k) (k+1)`.

## The factors of $X$ and $D'$

For $X$, `Family.numerator` and `Family.denominator` of `M.source` express both monodromy factors through the spectra of `M.source`.

For $D'$ the field `M.factors` says that $D'$ has the factors of $X$ with only the rank, $\psi_0$ and $\varphi_{\pi_0}$ replaced. `conjugateGL_update` shows that this replacement leaves the conjugated GL factor unchanged. Hence the monodromy factor of $X^{GL}\otimes\psi_0'$ (resp. $X^{GL}\otimes\varphi_{\pi_0'}$) is evaluated by `InitialTensorStatement` in the bases of `M.source`, on the shape `M.arthur` (resp. `M.standard`). This step is `monodromy_update`, applied through `monodromy_tensor`. Together with `num_eq` (from `M.infinitesimal`) and `den_eq` this gives

$$\mathrm{num}_{D'} = \epsilon_{D'}\cdot\texttt{initialDenominator}(\texttt{initialStrings (base C) + mixedStrings ρ (d-1)}),\qquad \mathrm{den}_{D'} = \epsilon_{D'}\cdot\texttt{initialDenominator}(\Delta).$$

## The scale and the common factor

`exists_scale` chooses $r$ with $r(s)\neq0$ and $\epsilon_X(s)=\epsilon_{D'}(s)\,r(s)^N$, where $N=t-d+2m-2=2k+2(m-1)$. The common factor is

$$\epsilon_{D'}(s)\,U(s)/r(s)^{(d-2)m+2}.$$

A string of length $l$ of $P$ is $r(s)^l$ times a string of `initialBlock` (`string_scale`), a segment product with $l$ segments of length $k'$ gains $r(s)^{k'l}$ (`segments_scale`), and a pair of length $l$ gains $r(s)^{2l}$ (`pair_scale`). The three expansion identities then reduce to the exponent identities

* `original`: $(d-2)m+2+N=d(m-1)+t$ (`exponent_original`, used in `scale_original`);
* `smaller`: $(d-2)m+2=(d-2)(m-2)+2(d-1)$ (`exponent_smaller`, used in `scale_smaller`);
* `ordinary`: $N=2(m-2)+2(k+1)$ (`scale_ordinary`).

## The cross ratio

`MixedCross.ratio` is a quotient of two normalized gamma factors of $T\otimes\mathrm{diag}(A)$ and $T\otimes\mathrm{swap}(A)$, where $A$ is `M.A`. Here `conjRep_gl` and `swapRep_swapRep` identify the left factor $T$ with the associated L-parameter of `X.D.factors.conjugateGL`. The λ-parameters of `diagonalA A` and `swapRep A` agree definitionally (`artinLambda_diagonalA`), so `tensorGL (1,1)` intertwines the two tensor products (`tensorGL_intertwine`). Then `normalizedGamma_div` turns the quotient of normalized gamma factors into the quotient of monodromy factors. `InitialTensorStatement` evaluates the monodromy factor of the diagonal tensor product on the shape `M.diagonal` as the numerator product over $\{(\rho_1,d),(\rho_1,d-2)\}$, that is, $S_dS_{d-2}$. It evaluates the swapped one on `M.swap` as the denominator product over `mixedStrings ρ (d-1)`, that is, the segment product (`denominator_mixed`). After scaling, the powers of $r$ cancel because $(d-2)+d=2(d-1)$, which gives the field `cross`.

The fields `k` and `A` of the expansion are `M.k` and `M.A`, so both equalities of the statement hold by `rfl`.

## Source

The parameter changes are those of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §7.6, pp. 132–137. The gamma factor bookkeeping (separating the epsilon values by a common scale and evaluating monodromy factors on tensor presentations) is a Lean route built on `JacquetGamma.Family` and on the module `JacquetScaling` (`exists_scale`, `JacquetGamma.scale` and its lemmas), which serve case (a) as well; it is not spelled out in the paper.
