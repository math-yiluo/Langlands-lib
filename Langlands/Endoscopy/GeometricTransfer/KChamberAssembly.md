# Real geometric transfer from samples on individual classes

This is a construction for the real case of Mœglin–Waldspurger, vol. 1,
I.5.2 and I.5.7. It uses the hypotheses of `Chamber.Presentation` at the
source class and **separately** at each realized target class. These
include the smooth parameter, the atlas and its estimates on a complete
stage. The construction takes these presentations as input. In the source
both the orbit representatives and the chamber presentation use
`KOrbital.stableSemisimpleClass K s`, defined with (st1).

In one presentation, `direction` selects the regular ray belonging to a
Taylor sample. The sample records its order, its chamber and the chosen
direction within that chamber. There are finitely many samples at each
order and countably many in all. The Taylor coordinate at that order is
exactly the ray derivative with the normalization of `ArchRay`.
The map reading all derivatives on those rays is injective (`separates`),
since it includes the coordinates of the closed realization of the local
quotient. By `ArchJetGenerators` each supported distribution vanishes on
tests whose sampled derivatives vanish through a sufficiently high order.

`RealStable.Chambers.coefficients` combines the realizations for a finite
union of stable classes through the germ isomorphism of
`ArchStablePartition`. Its indices consist of a realized class and a sample
on that class. In particular an empty union needs no chamber charts. The
resulting forms span the supported stable distributions. There is a bound
on the order for each distribution on the union. The support of a
transpose can therefore be checked on just these forms (`pull_iff`).

`KDiagram.Chambers.fibers` constructs the closed realizations of `StableFibers`
for the full diagram. It uses the given orbit representatives on the
source and the class decompositions for both the extended pairs and the
irrelevant restrictions. `compatible_iff` reduces the three support
conditions for restrictions and automorphisms to the sampled forms.

For `exists_class_sum` the additional inputs are raw matching as in
`KClassFiber`, class charts for the same prescribed sets, and `RayData`
for each sampled source direction. `directionsOfRows` supplies inversion
on this separating family. It gives injectivity on the local tests, so
`KClassPartition` expresses every measured source distribution over the
class as a finite sum over the data and the individual stable classes.
The target class indices in this sum are those of the presentations.
