# Finite span of the integrated induced action

`Langlands.Global.inducedConvolutionFiniteSpan` proves
`Langlands.Global.InducedConvolutionFiniteSpanStatement`. For fixed `v ∈ A²_P` and a
continuous, compactly supported test function `φ` with finite left `K_∞`-span and open
left level at the finite places, it selects finitely many members of `A²_P` and entire
scalar coefficients whose linear combination is the integrated induced action at
every complex parameter.

## Implemented proof

`parabolicLeviCenterRestriction` gives the finite unnormalized restriction of the
ambient enveloping center to the Levi center. Applying
`arithmeticHarishChandraFiniteness_of_leviCenterRestriction` to this comparison gives
arithmetic finiteness. Its rational adelic input comes from induction on Lie
dimension using the proper constant terms and their common cuspidal kernel.
`parabolicHarishChandraFiniteness_of_arithmetic_and_center` then uses arithmetic
finiteness and the same restriction theorem to bound parabolic forms by finitely
many translated Levi restrictions.

The proof also specializes the center comparison to the identity translate.
Evaluation of that restriction is pullback along the Levi inclusion, by multiplication
by the identity on the right. This supplies the comparison required by
`inducedConvolutionUniformCenterReduction`. Conjugation invariance of the ambient
center and compact differentiation on the Levi give a single cofinite ideal for all
output slices and all parameters, namely the cofinite ideal supplied for the input.

Write `f_λ = hK.inducedConvolution λ φ v`. The height increment in the integrand is
invariant under left parabolic multiplication. Thus the inducing quotient invariance
and split-component character of `v` pass to `f_λ`. The support of `φ` bounds the
height factor at each parameter, and the matrix height bound on right multiplication
gives moderate growth. Smoothness follows by differentiating the twisted input's
infinite slices under the compact integral. The weighted square norm is finite by
the Iwasawa Haar integration formula, right invariance of the Levi quotient measure
and Cauchy–Schwarz in the compact integration variables.

Right translation by a compact element moves to left translation of the kernel by a
Haar change of variable. The open left level of the kernel therefore supplies a common
open right level. The finite span of the left archimedean compact translates of `φ`
supplies one finite-dimensional space of right compact coefficient functions for the
whole family. `inducedConvolutionFiniteSpanReduction` uses the common ideal, level
and coefficient space to apply parabolic Harish-Chandra finiteness.

On the resulting finite-dimensional span choose a basis among the functions `f_λ`,
which satisfy the full square-integrable inducing predicate. A finite set of point
evaluations gives linear coordinates on this span. At each chosen point the integrand is
entire in the character parameter and bounded on the product of any compact parameter set
with the kernel support. The holomorphic parameter integral theorem makes every chosen
point evaluation entire. The fixed linear coordinate map therefore gives entire
coefficients. Equality holds as functions on the full adelic group at each parameter.

## Provenance

C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*
(1995), I.2.17, printed pp. 37–38 (PDF pp. 20–21), give the parabolic center
comparison and the finiteness theorem for parabolic automorphic forms. Their
comparison uses the half-modulus normalization of translated Levi restrictions.
The proof uses the unnormalized restriction, with the height increment constant
along each left Levi slice. The retained chapter is registered as
`moeglin-waldspurger-1995-growth-and-constant-terms`, SHA-256
`296dcb3e7170bb0c2689cf0c79136a43cd86976df2b4c51f027cf9365f7fe988`.

The finite span uses the constant-term argument of Harish-Chandra, *Automorphic
Forms on Semisimple Lie Groups* (1968), Chapter I, §6, printed pp. 19–20 (PDF
pp. 29–30). The retained copy is registered as
`provided-d0ff4732ff6b5d8ecf8562752577df639622e8aad2899ef307bc320213b534af`,
SHA-256 `c4711298f946d817aa3c888c7fd7fd1190800b2016abe5d3c2a363f6d7a51c31`.
J. Arthur, *An introduction to the trace formula* (2005), §7, printed pp. 32–34
(PDF pp. 44–46), gives the Iwasawa integration and induced action. The volume
is registered as `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`,
SHA-256 `88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.
