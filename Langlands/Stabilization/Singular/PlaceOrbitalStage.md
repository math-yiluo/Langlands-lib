# Local orbital distributions on compact supports

Fix a semisimple datum over a number field and an adelic point of its geometric class. The group is affine and locally of finite type. At each place, `PlaceOrbitalStageStatement` asserts that for every matching local point $y$ the orbit map from the left quotient by its centralizer to the local group, given by $g\mapsto g^{-1}yg$, is a closed embedding.

For a local Haar measure and `RegularOrbitalMeasures` on the matching locus, choose arbitrary complex weights $w(c)$ on ordinary conjugacy classes. Then
$$
f\longmapsto\sum_c w(c) O_c(f)
$$
is continuous and complex linear on every fixed compact support with the uniform norm. Here $O_c$ is `placeOrbitalValue`, using its chosen representative on matching classes and zero elsewhere. The expression uses `finsum`. The local compact finiteness assertion in `PlaceOrbitalValueStatement` concerns the same nonempty adelic class.

This auxiliary statement for the local distributions in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §9.3, pp. 392–393, equation (9.3.1), allows the weight to contain both the local sign and the transfer factor. It requires no compatibility among the different weights.
