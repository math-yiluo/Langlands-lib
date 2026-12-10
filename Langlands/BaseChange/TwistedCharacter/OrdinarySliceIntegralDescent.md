# Ordinary orbital integrals near a semisimple matrix as orbital integrals on its commutant

Let `K` be a nonarchimedean local field of characteristic zero (in Lean: a proper, second
countable, totally disconnected nontrivially normed field with `CharZero K`), and let
`x ∈ GL_n(K)` be semisimple, with commutant `S[x]`. Near
`u = 1`, the ordinary orbital integral at `u x` of a test function `f` on `GL_n(K)` is the orbital
integral at `u - 1` of one test function `b` on `S[x]` for the adjoint action of `S[x]ˣ`.

## Main declarations

- `exists_nhds_zero_of_isOpen_units`: if the units of `S` are open, a property of units holding on
  an open set containing `1` holds for all units `u` with `u - 1` in an open neighbourhood of `0`.
- `HasOrdinarySliceIntegralDescent μG μS f V b` (**slice descent of ordinary orbital integrals**):
  for every unit `u` of `S[x]` with `u - 1 ∈ V`, every right Haar measure `μT` on the centralizer
  of `u - 1` in `S[x]ˣ` and every quotient measure `νS` compatible with `μS` and `μT` for which the
  orbital integrals at `u - 1` converge, there is a regular right Haar measure `μH` on the
  centralizer of `u x` in `GL_n(K)` with the same image in `GL_n(K)` as `μT`; quotient measures
  `νG` compatible with `μG` and `μH` exist, and for each of them the orbital integral of `f` at
  `u x` equals the orbital integral of `b` at `u - 1`.
- `exists_ordinarySliceIntegralDescent`: for `K` of characteristic zero as above, `x` semisimple,
  a regular, inversion invariant, right Haar measure `μG` on `GL_n(K)` and a Haar measure `μS` on
  `S[x]ˣ`, there are an open neighbourhood `V` of `0`
  in `S[x]`, on which `1 + X` is a unit, and a test function `b` with
  `HasOrdinarySliceIntegralDescent μG μS f V b`.
- `HasOrdinarySliceIntegralDescent.orbitalIntegral_eq` (**the descent at the identity**): for the
  centralizer measure `μH` of `x` with the same image in `GL_n(K)` as `μS` and every compatible
  quotient measure, the orbital integral of `f` at `x` is `b(0)`.
- Auxiliary: `subsingleton_leftQuotient_of_forall_mem`, `continuousMulEquivOfForallMem`,
  `isCompatible_dirac_of_forall_mem` (the full subgroup and its one-point coset space),
  `twistedOrbitalIntegral_eq_of_map_eq` (orbital integrals at equal points for centralizer
  measures with equal images), `cyclicNorm_one_one`, `twistedCentralizer_entrywiseAut_one` (the
  trivial automorphism case of twisted centralizers).

## Proofs

`exists_ordinarySliceIntegralDescent` combines the Library's semisimple orbital descent
(`exists_ordinarySliceOrbitalDescent`, module `SemisimpleMatrixOrbitalDescent`), which gives `b`
and the equality of orbital integrals for centralizer measures related through the slice, with
the slice centralizer description `exists_twistedSliceCentralizer` for the trivial automorphism,
which identifies the centralizer of `u x` with the image of the centralizer of `u - 1`. The
existence of compatible quotient measures is `compatibleMeasureExists` for the closed centralizer.

At the identity, `u - 1 = 0` and its centralizer is all of `S[x]ˣ`, whose coset space is a single
point. The orbital integral of `b` at `0` for the point mass is `b(0)`; the descent gives a measure
`μH'` with the same image as `μS` for which the orbital integral of `f` at `x` is `b(0)`, and
`twistedOrbitalIntegral_eq_of_map_eq` transfers this to the given `μH`.

## Origin

Harish-Chandra's semisimple descent of orbital integrals: near a semisimple element `x`, orbital
integrals on `G` are orbital integrals on the centralizer of `x` (see J. Arthur and L. Clozel,
*Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula* (1989), Chapter 1,
§3).
