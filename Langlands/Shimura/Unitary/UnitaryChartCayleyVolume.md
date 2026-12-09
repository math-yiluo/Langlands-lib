# Haar volumes of small Cayley boxes in the unitary centralizer

For item U6, the normalization on compact open coordinate boxes implements the associated
measure construction on the multiplier-one centralizer. [Kottwitz, *Base change for unit
elements of Hecke algebras*, pp. 243–244](https://www.numdam.org/item/CM_1986__60_2_237_0/)

The Cayley relation identifies a level-\(m\) box with the image of the ball of radius
\(\|p\|^m\) in the tangent coordinates. The small boxes are compact neighbourhoods of the
identity. Reduction of integral coordinates modulo \(p^k\) gives the index \(p^{kd}\) of
the level-\((m+k)\) lattice in the level-\(m\) lattice of dimension \(d\), by the argument
used for the ordinary similitude chart in `KottwitzOrdinaryCayleyVolume`. The ultrametric
chart carries this index to a ratio of Haar volumes. Scaling Haar measure on one box
therefore prescribes the scale for all smaller boxes.

A determinant-one basis change gives a linear automorphism of the coordinate space.
Bounds on the automorphism and its inverse put both lattices inside the chart and give
a common deeper coordinate ball. The determinant comparison in `KottwitzCayleyBoxVolume`
gives equal indices over that ball, and the same chart volume formula gives equal Haar
volumes.
