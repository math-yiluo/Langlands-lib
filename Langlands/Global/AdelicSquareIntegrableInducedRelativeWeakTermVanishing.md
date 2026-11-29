# Relative weak constant terms of square-integrable inducing forms

Let `G` be connected reductive over a number field, with a closed
embedding into `GL_N` for `N ≥ 1` and a compatible standard parabolic
family. Fix a maximal compact `K` with `P₀(𝔸) K = G(𝔸)` and a
square-integrable inducing form along `P_J` for `K`.
`SquareIntegrableInducedFormRelativeWeakTermVanishingStatement` asserts
that its weak constant term along `removeSimpleRoot J α` is zero for
each simple root `α ∈ J`.

Along the fundamental positive ray for `α`, both the inducing form and
its ordinary relative maximal remainder tend pointwise to zero after
division by the square root of the ambient Siegel modulus. Their
difference gives the same limit for the ordinary constant term.

For the inducing form, factor the ambient ray point into a norm-one Levi
point and a split-center point. The half modulus of the split-center point
cancels the covariance factor on the form. A local square evaluation
bound controls the remaining value by a compact translate of the density
`normOneLeviSquareDensity`. The selected root logarithm is positive on the
Levi ray. Therefore `normOneSiegelRayTail` gives vanishing of the local
mass divided by the Levi Siegel modulus. Taking square roots yields the
normalized pointwise limit. For the remainder, the one-root decay factor
becomes a geometric sequence with ratio below one. The logarithmic height
of each power is bounded by an affine function of the power, so the
one-root gain dominates the polynomial height factor.

The ambient fundamental ray has a representative in the positive split
component of the relative maximal parabolic. The half modulus there is
the square root of the ambient Siegel modulus. Constant-term automorphy
and parabolic Harish-Chandra finiteness give a finite normalized exponent
expansion of the ordinary constant term. Applied to this expansion,
`normalizedRayStrictExponents` makes the normalized character strictly
subunitary at the split representative for each nonzero component. Any
unitary normalized character has absolute value one there. Hence all the
terms in the unitary sum vanish and the weak constant term is zero.

This argument uses the normalized Levi restriction of Mœglin–Waldspurger,
*Spectral Decomposition and Eisenstein Series* (1995), I.2.17, pp. 37–38,
and implements a pointwise form of the strictness argument in I.4.11,
pp. 75–77. The compact mass bound and its escaping-height tail replace
the use of Fubini along the continuous ray. Delorme's weak constant term
is the unitary sum from *On the spectral theorem of Langlands* (2023),
(3.2) and Definition 3.7.
