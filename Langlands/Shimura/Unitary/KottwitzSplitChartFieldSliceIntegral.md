# Twisted orbital integrals on a split chart factor as orbital integrals on the fixed algebra

Let `C : SplitChartCyclicFactor D q e` be continuous cyclic coordinates on the factor
`R = K_w ⊗[ℚ_p] L` of a split chart, with field factor `L'`, cyclic generator `τ = C.frobenius` of
`L'` over `F = K_w`, and coordinates `R ≅ L'^{m+1}`. This `τ` is the automorphism of `L'` induced
by one full cycle of the tensor Frobenius. In general it is not the relative arithmetic Frobenius
of `L'` over `F`. For example, take unramified extensions of `ℚ_p` of degrees two and three. In
their tensor product, `τ` acts on the degree-three subfield as the `p`-power Frobenius, while the
relative Frobenius over the degree-two field acts there by its square. For `z ∈ GL_n(R)` let `ẑ = C.orderedProduct z` be the
ordered product of its coordinates and `S[z] = fieldFixedAlgebra C z` the fixed algebra of
`X ↦ ẑ τ(X) ẑ⁻¹` in `M_n(L')`. For a unit `u ∈ S[z]ˣ` the slice point `z'` is `z` with its first
coordinate multiplied by `u`, so that its ordered product is `u ẑ`.

## Main declarations

- `HasFieldSliceIntegralDescent μH μS f V b` (**slice descent of twisted orbital integrals on the
  factor**): for every unit `u` of `S[z]` with `u - 1 ∈ V` at which the cyclic norm of `u ẑ` is
  semisimple, every right Haar measure `μT` on the centralizer of `u - 1` in `S[z]ˣ` and every
  quotient measure `νT` compatible with `μS` and `μT` for which the orbital integrals at `u - 1`
  converge, there is a regular right Haar measure `μJ` on the twisted centralizer of `z'` whose
  image under the first coordinate (`fieldCentralizerEquiv`) is the image of `μT`; compatible
  quotient measures `νJ` exist, and for each of them the twisted orbital integral of `f` at `z'`
  equals the orbital integral of `b` at `u - 1`.
- `exists_fieldSliceIntegralDescent`: if `ẑ` has semisimple cyclic norm, then for a regular right
  Haar measure `μH` on `GL_n(R)` and a Haar measure `μS` on `S[z]ˣ` there are an open
  neighbourhood `V` of `0` in `S[z]`, on which `1 + X` is a unit, and a test function `b` on `S[z]`
  with `HasFieldSliceIntegralDescent μH μS f V b`.
- `HasFieldSliceIntegralDescent.twistedOrbitalIntegral_eq` (**the descent at the identity**): for
  the twisted centralizer measure `μJ` of `z` whose first-coordinate image is the image of `μS`
  and every compatible quotient measure, the twisted orbital integral of `f` at `z` is `b(0)`.

## Proofs

`exists_fieldSliceIntegralDescent` combines the Library's twisted orbital descent on the field
factor (`exists_fieldOrbitalDescent`, module `KottwitzSplitChartFieldOrbitalDescent`), which
gives `b` and the equality of orbital integrals for centralizer measures related through the
slice, with `exists_twistedSliceCentralizer` for `τ` and `ẑ` (module `TwistedSliceCentralizer`),
which identifies the `τ`-centralizer of `u ẑ` with the image of the centralizer of `u - 1` under
the closed embedding `isClosedEmbedding_fixedUnits`. The three neighbourhoods are intersected;
compatible quotient measures exist by `compatibleMeasureExists`.

At the identity, the centralizer of `0` is all of `S[z]ˣ` with a one-point coset space, so the
orbital integral of `b` at `0` is `b(0)`; the descent gives a measure `μJ'` with the same image as
`μS` for which the twisted orbital integral of `f` at `z` is `b(0)`, and
`twistedOrbitalIntegral_eq_of_map_eq` (module `OrdinarySliceIntegralDescent`) transfers it to `μJ`.

## Origin

Semisimple descent of twisted orbital integrals in base change for `GL_n` (J. Arthur and
L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula* (1989),
Chapter 1, §3).
