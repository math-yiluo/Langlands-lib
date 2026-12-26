# Proof of stable evaluation and descent for the full Levi

The theorem `realFullStable_spec` proves `RealFullStableStatement` of the
module `Langlands.Stabilization.Local.WeightedReal.RealFullStable`. It
treats the full-Levi case of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1 (2016), V.1.3–1.4, pp. 474–479, on the
real auxiliary spaces of `RealStable`. The stable formula has no correction
term in this case. The proof imports only the statement module and uses
the results on `ArchIntegrals` and `ArchOrbital` that it imports.

## Stabilization and regular values

Use the chosen Haar measure downstairs to identify each tensor product
with its underlying test or distribution space (`HaarLine.testCoord`,
`HaarLine.distCoord`). Induction on tensors shows that measured
stabilization becomes `ArchIntegrals.stabilize` in these coordinates. Its
surjectivity, `ArchIntegrals.stabilize_surjective`, gives a measured
preimage by the inverse test coordinate. Evaluating the stable
distribution on this map agrees with the full-Levi pairing by the same
coordinate identity.

For a pure tensor the dual coordinate multiplies the evaluation, and the
test coordinate multiplies its argument. Expanding the measure in the
Haar basis identifies the product of these scalars with the contraction
\(m(n)\). For a regular distribution, replace the functional by its
specified evaluation and expand `ArchIntegrals.stable` as the finite sum
of the individual orbital integrals over the rational representatives.

## Local comparison

The locus of elements whose semisimple part lies in \(U\) is contained in
the inverse image of the closed set under the parameter composed with the
projection to the group downstairs. Enlarge the support of the
distribution to this inverse image (`ArchOrbital.supported_mono`). By
`ArchOrbital.mem_supported_iff` the distribution kills the corresponding
germ kernel. The cutoffs from `ArchIntegrals.stable_cutoffs` identify that
kernel with the closure of the subspace of tests whose regular
evaluations vanish near the closed set. The difference of the two
coordinated tests belongs to that subspace by the assumed eventual
equality. Thus the distribution takes the same value on both tests.

## Descent

With the prescribed finite orbit representatives, the measured inclusion
becomes `ArchIntegrals.forgetStable` in distribution coordinates. Its
injectivity follows from `ArchIntegrals.forgetStable_injective`, and the
pairing identity with invariant evaluation holds by definition in these
coordinates. A measured distribution killing the stabilization kernel
kills every raw test with zero stable sums in coordinates. Indeed such a
test projects to zero in the stable quotient, so take the inverse test
coordinate of its invariant class and apply the kernel hypothesis. Now
`ArchIntegrals.stableOver_iff` produces a stable distribution with the
required support. The inverse distribution coordinate gives the measured
lift, unique by injectivity. In the converse direction the pairing
identity reduces the evaluation to the value of a linear map at zero.
