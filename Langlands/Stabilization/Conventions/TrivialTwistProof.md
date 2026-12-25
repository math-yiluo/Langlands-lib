# Proof: the Levi spaces and determinants at the trivial twist

Module `Langlands.Stabilization.Conventions.TrivialTwistProof` proves
`Langlands.Stabilization.Conventions.TrivialTwistDeterminantStatement` (module
`Langlands.Stabilization.Conventions.TrivialTwistStatement`) as the theorem
`trivialTwistDeterminant`. The proof is pure linear algebra: at the trivial twist
`Ad(θ) − 1` is the zero endomorphism of `a_{G⁰}`, and every item follows from that.

## Three determinant lemmas

- `det_restrict_range_of_eq_zero`: if `e = 0`, the determinant of `e` restricted to its image
  is `1`. After substituting `e = 0`, the image is `⊥` (`LinearMap.range_zero`), a subsingleton
  module, and `LinearMap.det_eq_one_of_subsingleton` applies.
- `quotientDet_ker_of_eq_zero`: if `e = 0`, then `quotientDet (ker e) e = 1`. The kernel is `⊤`
  (`LinearMap.ker_zero`), so `V/⊤` is a subsingleton (`Submodule.Quotient.subsingleton_iff`),
  and again `LinearMap.det_eq_one_of_subsingleton` applies.
- `det_restrict_congr`: restrictions of one endomorphism to equal subspaces have equal
  determinants. The equality of subspaces is a hypothesis, substituted away, after which both
  sides agree definitionally.

## The spaces

In the namespace `TwistedLeviSpaces`, for `S` with `S.theta = LinearEquiv.refl ℝ S.center`:

- `theta_sub_one_eq_zero`: `Ad(θ) − 1 = 0`, since the identity equivalence has the identity
  as underlying linear map.
- `fixedSpace_eq_center`: `a_G = a_{G⁰}`. The kernel of `0` is `⊤`, and its image under the
  inclusion of `a_{G⁰}` is `a_{G⁰}` (`Submodule.map_top`, `Submodule.range_subtype`).
- `thetaRelative_eq_bot`: `a_{G⁰}^G = 0`. The image of `0` is `⊥`, and so is its image in `V`.
- `arthurRelative_eq_relative`: `a_M^G = a_M^{G⁰}`. Here `a_M^G` is the preimage of `⊥` under
  the projection to `a_{G⁰}`, that is the kernel of the projection, which is `a_M^{G⁰}`
  (`Submodule.projectionOnto_apply_eq_zero_iff`).

## The theorem

Items 1–3 of the statement are the three lemmas on the spaces. Items 4 and 5 are
`quotientDet_ker_of_eq_zero` and `det_restrict_range_of_eq_zero` with `e = Ad(θ) − 1`. Item 6
is `det_restrict_congr` with `arthurRelative_eq_relative`; the hypothesis `S.IsWeylAction w`
is not used. Neither is the finite-dimensionality of `V`: the determinant lemmas hold for
every real vector space, since `LinearMap.det` is `1` on a subsingleton module in any case.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
