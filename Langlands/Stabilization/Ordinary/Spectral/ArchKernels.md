# Smooth kernels with finite right compact types

The level characters of Arthur, *A stable trace formula I*, §3, pp. 38–39, and the transfer rows of §6, pp. 88–89, (6.6), motivate the following local construction for trace interpolation. It provides the archimedean kernel properties for the use of involuted pairs. These are derived test-function results.

Let $R$ realize a real reductive group $G$ in the units of a finite-dimensional real algebra $A$, and write $K$ for its maximal compact subgroup. `KernelRank.rightSpace` consists of the smooth compactly supported complex functions whose right $K$-translates span a finite-dimensional space. Smoothness uses the exponential charts of $R$. `arch` regards these functions as continuous compactly supported kernels.

## Separation

For compact $s\subset G$, first take a smooth compactly supported real function equal to one near $sK$. Regard it as complex valued and apply `RealReductiveGroup.kAverage` with weight one. The result $u$ is still smooth and compactly supported. It is right $K$-invariant by left invariance of Haar measure on $K$, and equals one on $s$ by the mass-one normalization.

Taking $s=\{1\}$ gives a kernel nonzero at the identity. For $x\ne y$, take $s=\{x,y\}$ and choose a real linear functional distinguishing their images in $A$. Composing with the inclusion of $\mathbb R$ in $\mathbb C$ gives $\ell:A\to\mathbb C$. The function
$$
  g\longmapsto u(g)\ell(R(g))
$$
is smooth by `Bridge.contMDiff_coe_toUnits` and separates $x$ and $y$. All its right $K$-translates belong to the image of the finite-dimensional complex space $\operatorname{Hom}_{\mathbb R}(A,\mathbb C)$ under $d\mapsto u(\cdot)d(R(\cdot))$, since translation by $k$ replaces $\ell$ by $a\mapsto\ell(aR(k))$.

## Closure and compact types

`arch_algebra` completes the `KernelAlgebra` proof by multiplying the finite-dimensional spaces containing the translates for products, and taking the image under conjugation for conjugates. The span of the generators equals the range of the linear map `arch`.

`arch_translated` uses the commutation of left and right translations. Left translating a kernel transports the finite-dimensional space containing all its right $K$-translates. In `arch_finite`, precomposition by inversion followed by complex conjugation sends that space to a finite-dimensional space containing all left $K$-translates of $g\mapsto\overline{f(g^{-1})}$.

These assertions apply to a given real reductive realization. Identifying it with a particular place group, lifting the projected convolutions to global tests and matching characters are separate steps.
