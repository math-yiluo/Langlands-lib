# The trace of the right-frame spherical test function

`sphericalTraceIdentity` proves `SphericalTraceIdentity hΦ B hconj` from
`KottwitzSphericalTrace` for every supplied `SphericalBaseChange` `B`, every
unramified chart, including the nonsplit ones, and every coefficient field,
representation and universe in the statement. If `K` is unramified at `p`
and `j > 0`, let `π` be admissible and let `P` be a right-frame Kottwitz
polynomial for `π`. Then the trace of `B.fj` on the level-fixed vectors is
the `j`th root power sum of `P` in every splitting field and under every
complex embedding. This is the unitary similitude form of Kottwitz (1984),
Theorem 2.1.3 and (2.2.1). The Satake calculation in `KottwitzSphericalTraceParameter` follows §2.3 of that paper.
`sphericalTraceIdentity` applies the resulting identity over the algebraic closure and transports root power sums to each splitting field.

## Conventions

*Hecke action.* `sphericalHeckeTrace` is the trace of the rational function
acting through `heckeAct` on the fixed vectors of the coefficient field `L`
of `π`. The classes `q` in `G ⧸ J` are left cosets `gJ`. For a `J`-fixed
vector `v`, the summand of `q` is the coefficient of `q` times the translate
`π(g) v`, which does not depend on the representative `g` of `gJ`. For a
`J`-bi-invariant function the sum of these summands is again `J`-fixed, so
the function acts on the fixed space.

*Satake normalization.* The polynomial `P` comes with a square root `s` of
`p` in the algebraic closure `Ω` of `L`, an inducing character `ξ` of the
torus and a normalized torus parameter `t`. For every rational cocharacter
`a`, `IsNormalizedLift` says `cocharPairing t a = ξ(a(p)) * s^(twoRhoPairing a)`,
where `twoRhoPairing` is the pairing with `2ρ`. Equivalently,
`ξ(a(p)) = cocharPairing t a * s^(-twoRhoPairing a)`, and `s^(-twoRhoPairing a)`
is the half-modulus `δ_B(a(p))^(1/2)` in the convention of
`KottwitzPrincipalSeries`. On the base level, the coset with Iwasawa exponent
`a` therefore has the weight `s^(-twoRhoPairing a) * cocharPairing t a`,
which is `ξ(a(p))`. The supplied `B.satake_eq` is an
identity of complex functions with the positive square root of `p`. It
pushes the extension exponents forward by the norm `normCochar` of length
`r = f * j`, where `f = localDegree p θ nfun`. On a norm the modulus exponent
is `r` times the source exponent.

*Frobenius.* `kottwitzFrameFrobenius` is the right-frame action of
geometric Frobenius from `KottwitzFramePolynomial`, written on the existing
exterior space `KottwitzSpace`. There it is `s^(f * d)` times the inverse of
the unweighted pinned Frobenius `kottwitzRep (G ^ f) (frobeniusElement G f x)`,
where `d = hodgeDim h` (`kottwitzFrameFrobenius_eq`). The transpose of its
matrix in the exterior basis is the transported action on the dual space. The
transpose has the same characteristic polynomial and power traces, so
`kottwitzFrameCharpoly` and the trace computation below can use the operator
on the existing space. `kottwitzFramePolynomialOf` takes
`x = torusElement t`.

*Coefficients.* The trace lies in `L`. The proof computes its image in `Ω`
and then transports the result to other fields.

## Proof

*Base trace.* Each base coset `q` has a representative `b_q` in the Borel
subgroup whose torus projection is the cocharacter point `a(p)` of its
Iwasawa exponent `a` (`baseBorelRepresentative`). Evaluation at the identity
is injective on the level-fixed vectors of the principal series, so they form
at most a line. For a fixed vector `v`, the translate of `v` by `b_q` has
value `ξ(a(p)) * v(1)` at the identity. By the normalization above this is
`cocharPairing t a * δ_B(a(p))^(1/2) * v(1)` with
`δ_B(a(p))^(1/2) = s^(-twoRhoPairing a)`. Comparing values at the identity
shows that the weighted sum of translates for a bi-invariant function is the
scalar `∑_q (coefficient of q) * ξ(a_q(p))` times `v`
(`induction_hecke_scalar`).
The fixed-vector map of a smooth subquotient is surjective in
characteristic zero (`Compact.CharZero.fixedVectorMap_surjective`), so the
fixed space of `π ⊗ Ω` has dimension one and the same scalar action. It is
nonzero by the principal-series hypothesis. The scalar extension equivalence
of fixed vectors intertwines the Hecke actions, and
`sphericalHeckeTrace_baseChange` moves the trace to `Ω`. Thus the image of
the trace of a base function is its sum over cosets of the weights above
(`sphericalTrace_base_sum`).

*Satake transfer.* In the complex identity `B.satake_eq`, the coefficients
at a fixed exponent share the nonzero factor `√p^(-twoRhoPairing a)`.
Cancelling it shows that `B.hom f` and `f` have equal rational coefficient
sums over cosets grouped by base exponent and by the norm of the extension
exponent (`SphericalBaseChange.mapDomain_baseExponent_of_satake_eq`). The same grouped sums can then be weighted
by `s` and `t` over any field of characteristic zero
(`sphericalTrace_extension_sum`).

*The minuscule test function.* Every coset in the support of `D.phi` has an
exponent with multiplier exponent one, binary diagonal entries and the Hodge
multiplicities at each CM label. The exponent is invariant under the `r`th
power of the Frobenius permutation (`phi_support_exponent`). For such an
exponent `a` the fibre has `p^(r * radicalDimension a)` elements
(`card_minusculeFibre`), and other exponents have empty fibres. Since
`2 * radicalDimension a = twoRhoPairing a + hodgeDim h`
(`two_radicalDimension_eq`), the normalized count is `s^(r * hodgeDim h)`
for every supported exponent. `exists_frameBasisWeight_iff_isMinuscule`
writes these exponents as `frameBasisWeight T` for tuples `T` of exterior
basis indices. Hence the extension sum is `s^(r * hodgeDim h)` times the sum
of `cocharPairing t (normCochar … r (frameBasisWeight T))` over the indices
`T` with Frobenius-stable weights (`minusculeSatake_sum`). The matrix size
is positive by `positive_size_of_sphericalBaseChange`. If it were zero, the
level would contain every point. The identity and `D.representative` would
then give one coset two multiplier exponents, contradicting uniqueness in
`B.extensionIwasawa`.

*Frobenius trace.* `trace_frameFrobenius_pow` evaluates the trace of the
`j`th power of the right-frame Frobenius operator to this same expression.
Over an algebraically closed field, the trace of `F^j` is the root power sum
of the characteristic polynomial of `F`, with multiplicity. The proof uses
`charpoly_pow` and the sum of the roots of the characteristic polynomial.
With the defining equation of `P` over `Ω`, this proves the identity for
`P` mapped to `Ω`.

*Other coefficient fields.* For a field `M` over `L` in which `P` splits,
`AlgebraicClosure L` embeds over `L` into an algebraic closure of `M`. Root
power sums of a split polynomial commute with field homomorphisms, and the
algebraic closure map of `M` is injective, which gives the identity in `M`.
A complex embedding `ι : L → ℂ` works the same way, because every polynomial
splits over `ℂ`.

The supporting computations are in `KottwitzTraceWeights` (exterior basis
and frame trace), `KottwitzGeometricDescent` (chart involution and
Frobenius descent), `KottwitzMinusculeSupport` (support of `D.phi`),
`KottwitzMinusculeFibres` (fibres as skew radical lattices modulo `p`) and
`KottwitzMinusculeCount` (their cardinality).
