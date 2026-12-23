# Principal comparison for a whole packet

`PrincipalMultiplicityStatement` is a finite-place reduction for the
uniqueness assertion in AGIKMS, Corollary D.1.3. It uses the principal
character relation on an unweighted sum of characters. This argument
applies at every finite cardinality, extending the use of the principal
comparison in the singleton case of the corollary.

Fix an ECR packet, principal data, and tests `R`. Require ECR1 and
`R.Realizes` with twisted distribution \(D\) and connected distribution
\(T=\sum_i\Theta_i\) for the given finite family of admissible
representations. Thus the sum must realize the connected packet value
on matching tests. The abstract ECR packet and the connected family
need only be related by this test identity.

On the twisted side assume a regular limit with coefficients \(c_r\)
for the given chart and independence of its regular distributions. On
the connected side take a `GermModel` over a nonarchimedean local field
of characteristic zero, its quotient orbit fiber, orbital data and a
scaled chart at scalars tending to zero. The Haar measure is regular
and right invariant. The group is locally compact, Hausdorff, totally
disconnected and sigma compact. Apply either the identity or an outer
average satisfying `OuterCompatible` to the connected chart.

Assume `AdjointTests` and `Transfers` for the resulting comparison,
with positive scale \(d\) and unit complex phases. Assume also
\(|c_r|=d\) for some twisted index \(r\). Then at each connected
regular index \(j\) the sum of the germ coefficients has norm one.
For any subgroup and character with `WhittakerLattices` at that orbit,
`AtOrbit` holds, including individual proportionality of Whittaker
functionals. The coefficients are the indicators of the nonzero
Whittaker spaces and exactly one member has such a space.

The component character of that member is a separate issue in D.1.3.
The principal relation used here is absent from the assumptions of
Theorem D.1.2 in general.
