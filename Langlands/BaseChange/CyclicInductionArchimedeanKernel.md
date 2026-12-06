# Positive matched archimedean kernels for cyclic automorphic induction

Cyclic automorphic induction from \(\mathrm{GL}_m\) over \(L\) to
\(\mathrm{GL}_{md}\) over \(K\), for a cyclic extension \(L/K\) of number fields
of degree \(d\), compares simple trace formulas of the two groups with test
functions that match place by place. At the infinite places of \(K\) the local
matching is given by Henniart and Herb, *Automorphic Induction for GL(n) (over
Local Nonarchimedean Fields)*, §7.7, by ordinary parabolic descent at split
places; the module `Langlands.BaseChange.CyclicInductionSmoothArchimedeanMatching`
adds smoothness, nonnegativity and positivity of the matching test.

To isolate a cuspidal representation of \(\mathrm{GL}_m(\mathbb A_L)\) by a
global test with nonzero trace, the archimedean test on
\(\mathrm{GL}_m(L_\infty)\) should be a smooth compactly supported kernel that is
nonnegative and positive at a prescribed point, and the matching test on
\(\mathrm{GL}_{md}(K_\infty)\) should be a smooth compactly supported kernel as
well. This module builds such a pair as products of local tests over the
infinite places of \(K\). It proves place-by-place matching of the factors; it
states no global matching identity for the products.

Smoothness on \(\mathrm{GL}_n(K_\infty)\) is membership in
`ArchimedeanGL.smoothFunctions K n` (real smoothness in the mixed matrix
coordinates), and a smooth compactly supported kernel is an element of
`ArchimedeanGL.SmoothCompactKernel K n`.

## Smooth functions through homomorphisms

`Langlands.Global.mem_smoothFunctions_of_unitHom`: let \(A\) be a
finite-dimensional real Banach algebra, \(\rho:\mathrm{GL}_n(K_\infty)\to
A^\times\) a continuous homomorphism and \(F:A\to\mathbb C\) a function that is
smooth on the open set of units. Then \(g\mapsto F(\rho(g))\) is smooth on
\(\mathrm{GL}_n(K_\infty)\). The proof uses that a continuous homomorphism of
these Lie groups is smooth (`LinearLieGroup.finiteDimensionalUnitHomSmooth`) and
composes. `Langlands.Global.prod_mem_smoothFunctions` shows that finite products
of smooth functions are smooth.

## Coordinates at the infinite places

All declarations below are in the namespace `Langlands.BaseChange`.

- `Langlands.TraceFormula.infiniteAdelicGLCoordinates L m` identifies \(\mathrm{GL}_m(L_\infty)\) with
  \(\prod_w \mathrm{GL}_m(L_w)\) over the infinite places \(w\) of \(L\).
- `infiniteLocalGL K L m v` is the homomorphism
  \(\mathrm{GL}_m(L_\infty)\to\mathrm{GL}_m(K_v\otimes_K L)\) that collects the
  components at the places \(w\mid v\) and reads them through
  `infiniteWeilMatrixCoordinates`
  (`infiniteWeilMatrixCoordinates_infiniteLocalGL`). It is continuous
  (`continuous_infiniteLocalGL`).
- `exists_isCompact_infiniteLocalGL`: if compact sets \(C_v\) are given for all
  infinite places \(v\) of \(K\), the elements whose components above every
  \(v\) lie in \(C_v\) lie in one compact set.
- `infiniteLocalProduct K L m f` is \(g\mapsto\prod_v
  f_v(\text{infiniteLocalGL}_v(g))\). It is continuous and compactly supported
  when every \(f_v\) is (`continuous_infiniteLocalProduct`,
  `hasCompactSupport_infiniteLocalProduct`).
- `infiniteUpperGL N v` is the component \(\mathrm{GL}_N(K_\infty)\to
  \mathrm{GL}_N(K_v)\), and `infiniteUpperProduct N φ` is
  \(g\mapsto\prod_v\varphi_v(g_v)\), continuous and compactly supported when every
  \(\varphi_v\) is (`continuous_infiniteUpperProduct`,
  `hasCompactSupport_infiniteUpperProduct`).

## A positive point of the split matching

`exists_pos_of_smoothSplitArchimedeanMatching`: assume
`CyclicInductionSmoothSplitArchimedeanMatchingStatement hm a ha ha' e he he' b ϖ Δ`
for a ring isomorphism \(a:F\cong A\) with \(A=\mathbb R\) or \(\mathbb C\) and a
splitting \(e:E\cong F^d\). For Haar measures \(\mu_G,\mu_H\) and any
\(h_0\in\mathrm{GL}_m(E)\) there are compactly supported continuous tests
\(\varphi\) on \(\mathrm{GL}_{md}(F)\) and \(f\) on \(\mathrm{GL}_m(E)\) such that

- \(\varphi\) and \(f\) are weighted transfer matching
  (`AreWeightedTransferMatching` for the restriction embedding \(\iota\) of
  \(b\)),
- \(\varphi\) is smooth in the coordinates given by \(a\) and takes nonnegative
  real values,
- the extension by zero of \(f\), read in the split Levi coordinates
  `cyclicInductionArchimedeanLeviEquiv`, is smooth on the invertible block
  tuples, \(f\) takes nonnegative real values, and
  \(\operatorname{Re} f(h_0)>0\).

The proof takes a nonnegative smooth compactly supported function on
\(\mathrm{GL}_{md}(A)\) that is positive at the image of \(\iota(h_0)\)
(`positiveSymmetricSmoothKernel`), sets \(\varphi\) to its pullback along
\(a\), and applies the matching statement to \(\varphi\).

## Smoothness of the local factors on the adelic groups

- `infiniteLeviUnits` reads \(\mathrm{GL}_m(L_\infty)\) in the units of the
  algebra `LeviBlocks` of block tuples, through `infiniteLocalGL` and the split
  Levi coordinates; it is continuous (`continuous_infiniteLeviUnits`).
  `mem_smoothFunctions_infiniteLocalGL`: if the extension by zero of \(f\) in the
  Levi coordinates is smooth on the invertible block tuples, then
  \(g\mapsto f(\text{infiniteLocalGL}_v(g))\) is smooth on
  \(\mathrm{GL}_m(L_\infty)\). The units of `LeviBlocks` are exactly the tuples
  of invertible blocks, so this is `mem_smoothFunctions_of_unitHom` with
  `leviExtension_val`.
- `mem_smoothFunctions_infiniteUpperGL`: if \(\varphi\) on
  \(\mathrm{GL}_N(K_v)\) is smooth in the coordinates given by \(a\), then
  \(g\mapsto\varphi(g_v)\) is smooth on \(\mathrm{GL}_N(K_\infty)\), by
  `mem_smoothFunctions_of_unitHom` and the smooth extension
  `Archimedean.contDiffOn_unitsExtension`.

## Product kernels

`prod_eq_ofReal_prod_re`: a finite product of complex numbers with zero
imaginary parts is the real number given by the product of their real parts.

`exists_smoothCompactKernel_infiniteLocalProduct`: let \(P_v\) be a property of
compactly supported continuous tests on \(\mathrm{GL}_m(K_v\otimes_K L)\). If for
every infinite place \(v\) and every point \(h_0\) some test \(f\) with \(P_v(f)\)
takes nonnegative real values, has \(\operatorname{Re} f(h_0)>0\), and gives a
smooth function \(f\circ\text{infiniteLocalGL}_v\), then for every
\(g_0\in\mathrm{GL}_m(L_\infty)\) there are tests \(f_v\) with \(P_v(f_v)\) and a
kernel \(\kappa\) in `ArchimedeanGL.SmoothCompactKernel L m` with
\(\kappa(g)=\prod_v f_v(\text{infiniteLocalGL}_v(g))\), nonnegative real values
and \(\operatorname{Re}\kappa(g_0)>0\). The tests are chosen at the components of
\(g_0\).

`exists_smoothCompactKernel_infiniteUpperProduct`: for tests \(\varphi_v\) on
\(\mathrm{GL}_N(K_v)\) with nonnegative real values such that every
\(g\mapsto\varphi_v(g_v)\) is smooth, the product \(\prod_v\varphi_v(g_v)\) is a
kernel in `ArchimedeanGL.SmoothCompactKernel K N` with nonnegative real values.

## The kernels for cyclic induction

`CyclicInductionInfinitePositiveKernelsStatement` concerns number fields
\(K\subset L\), integers \(m>0\) and \(d\), Borel measurable structures on the
local groups, and the following data:

- a basis \(b\) of \(L\) over \(K\),
- a unitary Hecke character \(\chi\) of \(K\) whose infinity component is
  trivial (`HasPrescribedInfinityComponent 1`),
- \(\sigma\in\mathrm{Gal}(L/K)\) with `IsCyclicAlgebra σ d`,
- at every infinite place \(v\) of \(K\), a splitting
  \(e_v:K_v\otimes_K L\cong K_v^d\) of \(K_v\)-algebras carrying
  \(1\otimes\sigma\) to the cyclic shift `splitCyclicShift`,
- a nonzero \(e_0\in L\) with \(\sigma(e_0)=(-1)^{m(d-1)}e_0\),
- trivial determinant weights \(\varpi_v\), Haar measures \(\mu_{G,v}\) on
  \(\mathrm{GL}_{md}(K_v)\) and \(\mu_{H,v}\) on \(\mathrm{GL}_m(K_v\otimes_K L)\),
- a point \(g_0\in\mathrm{GL}_m(L_\infty)\).

It asserts tests \(\varphi_v\) on \(\mathrm{GL}_{md}(K_v)\) and \(f_v\) on
\(\mathrm{GL}_m(K_v\otimes_K L)\) at every infinite place, compactly supported and
continuous, and kernels \(\Phi\in\) `ArchimedeanGL.SmoothCompactKernel K (m * d)`
and \(\kappa\in\) `ArchimedeanGL.SmoothCompactKernel L m`, such that

- \(\varphi_v\) and \(f_v\) are weighted transfer matching for the restriction
  embedding of \(b\otimes K_v\), the weight \(\varpi_v\) and the local factor
  `cyclicInductionPlaceFactor b χ hχ σ e₀ (.inl v)`,
- \(\Phi(g)=\prod_v\varphi_v(g_v)\) and
  \(\kappa(g)=\prod_v f_v(\text{infiniteLocalGL}_v(g))\),
- \(\Phi\) and \(\kappa\) take nonnegative real values, and
  \(\operatorname{Re}\kappa(g_0)>0\).

`cyclicInductionInfinitePositiveKernels` proves it with the data as hypotheses,
and `cyclicInductionInfinitePositiveKernelsStatement` proves the closed statement.
At each infinite place \(v\) the proof distinguishes real and complex places,
obtains the smooth matching statement from `cyclicInductionRealPlaceSmoothMatching`
or `cyclicInductionComplexPlaceSmoothMatching`, applies
`exists_pos_of_smoothSplitArchimedeanMatching` at the component of \(g_0\), and
transfers smoothness to the adelic groups with
`mem_smoothFunctions_infiniteLocalGL` and `mem_smoothFunctions_infiniteUpperGL`.
The two product lemmas then assemble \(\kappa\) and \(\Phi\).
