# Scalar wall parameters and transverse lines

The scalar factors for a single wall are functions of one complex
variable. Their use on a full split dual requires meromorphy there and
a section of the chosen one-dimensional coordinate on which one can
also restrict the intertwining integral. This module derives these two
facts without fixing a particular root system or a normalization of
the wall direction.

## Meromorphic functions

For a function \(c\) meromorphic at every point of \(\mathbb C\), its
analytic locus is open and dense by punctured analyticity. A surjective
continuous complex linear functional \(\pi\) is open, so the inverse image
of this locus is again open and dense. `isMeromorphicOn_wall` applies
`isMeromorphicOn_comp_affine` from `KPFiniteWhittakerAnalyticHelpers`
to obtain local holomorphic denominators for \(c\circ\pi\) with precisely
this choice of domain. `isMeromorphicOn_wall_prod` iterates the product
rule and takes the intersection of the chosen domains. Coincident or
intersecting walls cause no problem.

## Split parameters

For a real split vector \(H\), `P.wallEval H` sends \(\nu\) to \(\nu(H)\).
Evaluation at \(kH\) gives the graded shift \(k\nu(H)\), and evaluation
at \(-H\) negates it. For \(H\ne0\), positivity of the trace form \(B\)
gives a real direction \(\delta=B(H,-)/B(H,H)\) with \(\delta(H)=1\).
This proves surjectivity and allows `wallEval_meromorphic` to apply the
scalar result. The affine section `P.wallLine H t` is
\[
  z\longmapsto t+(z-t(H))\delta .
\]
It is differentiable, returns to \(t\) at \(t(H)\), and takes imaginary
arguments to imaginary parameters when \(t\) is imaginary.

For a `MeromorphicExhaustion`, `exists_admissible_wallLine` chooses the
anchor \(t\) in a prescribed nonempty open set and simultaneously outside
the zero sets of every entire denominator, using `dense_common` on the
finite-dimensional complete split dual. Evaluation at \(t(H)\) then
excludes identically vanishing restricted denominators. The open set can
be chosen in a convergence region. This choice does not require the anchor
to be imaginary. Identifying \(H\) with the correct multiple of a coroot
for a particular representation and proving that its integral depends
only on this coordinate are separate questions.
