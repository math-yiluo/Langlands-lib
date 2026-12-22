# Transport and central character projection

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.2.2, pp. 957–959, uses the analogues of VIII.1.6(3)–(5) to define
stable compact theta for auxiliary data. `StableTransportStatement` gives
three consequences of equivariance in the systems of
[StableTheta](StableTheta.md).

1. `TransportStatement` compares two systems indexed by the same groups.
   The maps on ordinary classes carry lifts of transferred classes to lifts
   of the corresponding transfers. `Intertwines` also pairs the proper
   parameters with equal coefficients and identified smaller groups. If
   the base rows commute with the changes of inputs and outputs, so do the
   subtractions, provided the receiving maps descend at smaller groups.
   For an endomorphism of a single system this applies to a central
   translation, an affine character multiplier or a height multiplier
   satisfying the stated transfer and ordinary map laws.
2. `CentralProjectionStatement` treats a central character $\chi$. The
   compact projection $P$ is surjective and its kernel is contained in
   the span of differences $\tau_z x-\chi(z)x$. Translations commute with
   transfer and the base maps in the preceding sense. Assume the output
   projection $Q$ satisfies $Q(\rho_z y)=\chi(z)Q(y)$ for $y$ in the
   image of the subtraction $T$. Then there is a unique linear map $F$
   with $F(Px)=Q(Tx)$. In applying this to central integration one can
   use a target restricted to classes admitting that projection. Only
   its values on the specified images matter.
3. `ComparisonStatement` compares two such descended maps on a common
   extension. The map $a$ on the source and $b$ on the target model
   multiplication by the affine character of the fibre product. Given
   the base and transfer laws and the two projection identities
   $P'a=qP$ and $Q'b=pQ$ (the latter on the image), the descended maps
   satisfy $F'q=pF$.

The result is the formal descent and comparison argument. It takes the
input kernel bound, projections, identifications, and the actions on the
common extension as data. Construction of that extension, convergence of
the central integrals and normalization of Haar measures are separate
geometric and analytic questions.
