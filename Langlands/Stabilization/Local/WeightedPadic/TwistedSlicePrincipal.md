# Principal fibers in translated coordinates

`SliceTopology.right_invariant` passes unimodularity from a group to a finite-index extension through an open embedding. Pull the ambient Haar measure back to the subgroup. Its right invariance on a compact set of positive measure shows that the ambient modular character is trivial on the image. Each group element has a positive power in the image, which suffices for a positive real character.

`exists_lift` transports ordinary conjugation by the stabilizer \(C\) through an embedding \(e:Y\to G\) with invariant image. Continuity follows from the embedding property. The inverse of the resulting homeomorphism \(\beta(c)\) is \(\beta(c^{-1})\).

`principal` applies `Distribution.PrincipalCharacterStatement` under the geometric assumptions of a slice for the right action \(a\). If \(\rho\) restores the original coordinates, the projection is
\[
  \pi(g,y)=\rho(a(g^{-1},e(y))).
\]
Inversion makes left multiplication by \(k\) correspond to the specified forward action \(\alpha(k)\). When \(\pi(g,y)=\pi(k,z)\), the element \(b=g^{-1}k\) transports \(e(y)\) to \(e(z)\). The transporter hypothesis puts \(b\) in \(C\), where the right action is conjugation by the inverse. Thus \(z=\beta(b^{-1})y\). Conversely these pairs have the same image by the action law. The chart hypotheses give openness and closed image after inversion and translation. The resulting test map uses full stabilizer orbits and covariance for the indicated finite-index subgroup, and the ambient orbit can be reindexed by inversion.
