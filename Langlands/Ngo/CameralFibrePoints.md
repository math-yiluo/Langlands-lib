# Points of a stabilizer along a section

For an action of $G$ on $Z$, a section $\varepsilon:C\to Z$ and a parameter $c:T\to C$, `Fibre.point` sends a point of the stabilizer to its image in $G(T)$. The base change equivalence identifies its range with the elements fixing $\varepsilon c$, by the range criterion of `StabilizerTransportProof`. If the target $Z$ is separated over the base, the stabilizer inclusion is a closed immersion, giving injectivity even on underlying scheme maps.

This description is natural under precomposition. Given compatible maps of the group and the acted-on object carrying one section value to another, `Fibre.change` lifts the map of ambient groups to a homomorphism on these point groups. Existence follows from the range description and the group laws follow by injectivity. This supplies the change of parameter needed for the Kostant stabilizer.
