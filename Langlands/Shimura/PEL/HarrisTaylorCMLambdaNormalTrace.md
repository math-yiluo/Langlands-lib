# Geometric trace on λ-adic cohomology for normal level inclusions

For a normal level inclusion \(V\le U\), the actual geometric stages
carry the trace on the finite étale torsor for \(U/V\).
Write \(e\) for an admissible exponent of this inclusion,
\(a=\ell^e\) and \(m=|U/V|\). The stagewise trace multiplied by
\(a^2m\) is a map of inverse systems. After taking its limit and
extending scalars to \(K_\lambda\),
`cmHarrisLambdaNormalTrace` divides by \(a^2m\).

The comparison `cmHarrisLambdaLevelCohomology_map_hom_hom` expresses
the restriction and the inverse right translations through the
underlying scaled level maps, dividing each by \(a\).
`cmHarrisLambdaNormalTrace_comp_pullback` then identifies the trace
after restriction with \(m\) times the identity.
`cmHarrisLambdaPullback_comp_normalTrace` identifies the reverse
composite with the unweighted sum over the deck transformations.
Both identities use the geometric stage trace formulas and the
nonvanishing of \(a\) and \(m\) in \(K_\lambda\).
In particular, the second identity identifies the geometric trace
with the level trace under the tower fixed-vector comparison.
For a normal level refining the intersection level of a double coset,
`cmHarrisLambdaNormalTrace_comp_transporter` first pulls back along its
transporter and then applies this geometric trace. Dividing by the
index of the refinement in the intersection gives the existing Hecke
operator.

For the level local systems and their transporters, see Harris–Taylor,
*The Geometry and Cohomology of Some Simple Shimura Varieties*, III.2.
