# Opposite factors of primitive integral points

For the rank-one calculation of W. Casselman, *The unramified principal series of p-adic groups I. The spherical function*, Compositio Math. 40 (1980), §1, pp. 390–391 and §3, Lemma 3.2, pp. 398–399, the proof needs integral factorizations on the first shells. Here primitivity means integrality with nonidentity reduction.

`levelOne` transports the congruence subgroup through the point identification. The membership lemmas express both this subgroup and the hyperspecial group in terms of integral sections. The former is open, contained in the latter and normal there.

Given a primitive point on a positive root ray, apply rational rank-one factorization to obtain its opposite pair. Transport the pair to the generic fibre of the extended split torus. The Library's `integral_oppositeFactors_of_residueQuotient` applies with the identity map on the special fibre. The fibre is connected reductive, the residual split torus is maximal, and the point has nonidentity image by primitivity. Positivity follows by invariance of the pairing under transport. Consequently both factors are integral. `integralPairs` packages this conclusion for the shell argument.
