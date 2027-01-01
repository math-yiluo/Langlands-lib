# Ordinary prenorms and stable orbits

`PrenormParameters.ParameterClassesStatement` asks for a `ClassComparison hG C`
over a number field, for each `Comparison M` on a common chart. It expresses
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.1.2, pp. 751–756, and the realization assertion of VII.1.3, pp. 756–757,
in the two conventions for stable classes.

## The domain

`space hG θ` packages the given group, reductivity proof and twisting
automorphism as a `StableCorrespondence.Space`. On rational points the two
semisimplicity conditions describe a geometric Borel pair stable under the
adjoint action. `MW.Semisimple` uses equality of subgroup images and
`Space.Point` uses automorphisms of the two subgroups making the inclusions
commute with this action. `point` must identify these subtypes over the identity
of rational points. `classes` must send the quotient class of each point to its
actual stable orbit, an element of the range of `Space.orbit`. Both conventions
use `StablyConjugate`, including its condition on the stable transporter.

## The commuting square

The embedding `chiDesc` has the type of the global `chi` field of
`Input.Parameters` in `ParameterCoefficients` when its space and source are
`space hG θ` and `M.coords`. The field `ordinary` requires

$$
  \Phi(\chi_{\mathrm{ord}}(c)) = \chi_{\mathrm{desc}}(\mathrm{classes}(c)).
$$

Here $\Phi$ is `C.phi` on **all** parameters. `image` expresses the equivalence
of membership in the two images, including the case of empty rational fibre.
This construction specifies a choice of the injection. An independently
supplied injection would require a comparison of its values.

The two formulas `associated` and `compute` evaluate the embedding on the
class of a point using any ordinary prenorm with an associated positive pair,
or using the positive readout of any chosen transporter into the framed torus.
Such transporters express the choice of Borel pair in the fixed frame as in
`OrdinaryParameters`. For two such readouts, `choices` requires `Related` on
the descent pairs exactly when the points are stably conjugate. In particular,
changing the Borel pair or the stable representative preserves the quotient
value, as in VII.1.2(ii) and (iv).

Under the joint hypotheses `IsQuasiSplit G` and `MW.InnerTwist θ`, `realizes`
requires a rational representative for every positive pair, with the single
transporter of `MW.Realizes` and the specified descent value. The last field
then requires bijectivity. Only injectivity and the comparison of values and
images are asserted in general.
