# The real Harish-Chandra Schwartz space

`RealReductiveGroup.schwartzSpace` is the membership predicate for
`𝒞(⁰G)` with the spherical function `sphericalXi` and the length
`cartanLength` restricted from `G` to `⁰G`. It asks for smoothness and
finiteness of `schwartzDerivativeSeminorm` for every pair of words of
invariant derivatives and every nonnegative real exponent.

The map `⁰G → G → 𝔸ˣ` is a closed embedding. `zeroGroupLieAlgebra` is
the real subspace of `𝔸` whose one-parameter subgroups lie in this
closed image. `zeroGroupExp` transports the image's exponential to
`⁰G`. `IsSmoothOnZeroGroup` expresses smoothness at `g` by testing
`X ↦ f(g exp X)` at zero, using the exponential chart of the closed
subgroup.

`leftInvariantDerivative` differentiates `f(g exp(tX))` at zero and
`rightInvariantDerivative` differentiates `f(exp(tX) g)` there.
`mixedInvariantDerivative` composes the derivatives, with the empty
word giving the identity. Words in the real Lie algebra span the
complex universal enveloping algebra over `ℂ`, so bounds for pairs
of words give bounds for every pair of its elements by linearity and
the triangle inequality.

`schwartzDerivativeSeminorm` applies `HarishChandraSchwartz.nu` to the
mixed derivative. It gives the supremum of the absolute value of
that derivative times `Ξ⁻¹ (1 + σ)^r`. Since `σ ≥ 0`, a seminorm with
nonnegative real exponent `r` is bounded by the one with integer
exponent `⌈r⌉`.

`schwartzSubmodule` bundles the functions satisfying `schwartzSpace`
as a complex submodule. The construction uses the smoothness of the
parameterized multiplication curves in exponential coordinates.
Differentiation in the curve variable preserves smoothness and is
complex linear in the function. Iterating these operators gives
linear mixed derivatives, so the triangle inequality and homogeneity
for `HarishChandraSchwartz.nu` apply to every pair of words.

`schwartzSeminormFamily` takes the real value of each finite weighted
supremum on this submodule. `schwartzTopology` gives the topology
induced by these seminorms, as expressed by `schwartzWithSeminorms`.

The weighted supremum definition is from Knapp, *Representation
Theory of Semisimple Groups* (1986), §XII.4, printed p. 450, with
the spherical function and Cartan weight as in `SphericalFunction`.
