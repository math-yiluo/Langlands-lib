# Whittaker equations for a minimal gallery of split walls

This is a conditional application of the reduction of AGIKMS v3, §§2.1–2.3, with the normalization of §1.7 and the two forms of the equality in Theorem 1.8.1. It applies when every oriented wall has a real or complex split description. The theorem for a general tempered Levi, the verification of the split descriptions for a given group and the identification of its pinned constants are beyond this construction.

## Inputs

For a real reductive group with its Borel measurable space, write $S$ for the source parabolic pair and $j$ for a compact label. Denote its lift by $w:S\to P_j$ and its action on parameters by $t\mapsto wt$. Fix a subgroup $U$ and character $\chi$. `RootSpectrum.SplitPresentation` collects the following requirements.

* $S$ is minimal. The representation $\sigma$ of its zero Levi is irreducible unitary and the inducing form $\ell$ is continuous and nonzero.
* The root bases $B$ are Cartan paired, the root measure scale $r\ge0$ is nonzero, and the root spectrum $D$ has trace axes. The ambient `WallTests` are required for the unnormalized integrals on the chamber labels, for these bases, scale, coefficient and spectrum.
* `SplitWalls` supplies a split description of a ratio lift for some pair of labels at every oriented crossing, including the inner reflected tests, identifications of the cells, coefficients, grades and axes and the indicated scale $q_\alpha$. See [ArchimedeanSplitGallery](ArchimedeanSplitGallery.md).
* Each cell $c_i$ is generic for its pair and $\chi$ with some flag datum. At equal chambers the cells are related by `TranslatedCells`, including the right multiplication of the long elements by the relative representative and measure preservation over the identity on group elements.

## Normalization at the original lift

For constants $k_\alpha\in\mathbb C^\times$, let $I$ be the directions lost from the base chamber to $j$. `RootBases.labelMeasure` is the quotient measure for the base and target labels, transported along the equality of their ratio lift with $w$. `pinnedProduct` is the function
$$z\longmapsto \prod_{\alpha\in I} k_\alpha\, D_\alpha.\mathrm{pinned}(z(H_\alpha)).$$
The family `SplitPresentation.family` is constructed from the ambient tests by [ArchimedeanPinnedGallery](ArchimedeanPinnedGallery.md). `byIntegral` proves it has this measure and multiplier. It transports the integral along the same equality of lifts and uses the identity action on the initial parameter. `ByIntegral` means that there is a meromorphic family realizing the integral on its regular domain inside the open region of convergence of the weight, and that the normalized family is regular on imaginary parameters and agrees on compact-finite vectors with this family scaled by the indicated meromorphic multiplier.

## Comparison and the two equations

Now assume `CuspidalJacquetExistence` and $\operatorname{Re}t(X)=0$ for every $X$. Assume `StableAt` from the base label to $j$ at $t$ and $q_\alpha=k_\alpha$ in $\mathbb C$ for every $\alpha\in I$. [ArchimedeanRayTransport](ArchimedeanRayTransport.md) gives sufficient criteria for stability for a self-lift or with a twist. `StableAt.splitWeight_one` cancels the spectral part using the bijection of positives and cancels the remaining constants direction by direction.

`SplitPresentation.comparison` first uses `SplitWalls.atLabel` for the constructed family. It then gives the Jacquet comparison for **every** family $N$ satisfying `ByIntegral` for this measure and multiplier, in any compact picture. Indeed the constructed family can be rebased into that picture. The transported measure satisfies the measure law and is finite on compact sets. `NormalizedBy.unique` gives equality of operators at $t$ by unitarity, imaginary regularity and the existence of opposite representatives. This preserves the comparison with the same nonzero entire Jacquet families.

For any entire Jacquet families $\Omega_0,\Omega_j$ for $c_0,c_j$ with the specified character, form and respective coefficients $\sigma,w\sigma$, uniqueness yields `SplitPresentation.whittaker`,
$$\Omega_j(wt)\circ N(t)=\Omega_0(t).$$
For `SplitPresentation.exceptional` take a compact label $\varepsilon$ in the base chamber whose lift carries the parabolic pair, and an entire Jacquet family $L$ at $c_\varepsilon$ for the transported coefficient. Translation gives an entire family on $c_0$ by precomposition with the source translation. Applying the first identity gives
$$\Omega_j(wt)\circ N(t)=L(\varepsilon t)\circ\mathrm{left}(\varepsilon,\sigma,t).$$
The extra operator thus acts on the source. The choice of a determinant-minus-one representative in the orthogonal application is a geometric input.
