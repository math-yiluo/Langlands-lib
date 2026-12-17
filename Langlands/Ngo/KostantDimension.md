# The stabilizer dimension on the orbit of the section

`Langlands.Ngo.range_sectionOrbit_subset` proves the forward containment
in the regular orbit theorem. It assumes smoothness of the orbit map into
the Lie scheme and uses the prescribed action, characteristic map and
Kostant section.

## Relative dimension

Write $d=\dim G$ and $r$ for the rank of the torus character lattice.
The Lie scheme has dimension $d$ by the computation of the dimension of
the identity cotangent space and the polynomial description of the
symmetric algebra. The toral base has dimension $r$ since the toral
polynomial algebra is integral over the invariant subalgebra of the finite
Weyl group. Both schemes are smooth over the field, the latter by the
section retraction.

The source $G\times\mathfrak c$ is irreducible by geometric irreducibility
of the group and integrality of the toral base. Thus the smooth section
orbit has constant relative dimension $n$. Computing the dimension of the
source over the field first through the Lie scheme and then through the
group gives $n+d=r+d$, so `sectionOrbit_relativeDimension` obtains $n=r$.

## Centralizers

The stabilizer over the section is the pullback of the section orbit along
the section. Indeed the characteristic map recovers the parameter of any
translate. Fibre dimensions are unchanged in the pullback comparison,
and the fibre of the orbit map over a section value contains the identity
translate. Smoothness of relative dimension $r$ therefore gives dimension
$r$ for the stabilizer there. For a translate, `dim_stab_act` compares the
pullbacks of the stabilizer along the action and projection using conjugation.
This proves the rank condition on the entire image. Smoothness makes this
image open, so it lies in the interior of the rank locus, `lieRegular`.
