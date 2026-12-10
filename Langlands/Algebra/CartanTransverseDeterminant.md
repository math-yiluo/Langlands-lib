# Transverse adjoint determinant on a splitting Cartan

For a parameter \(s\) in a splitting Cartan, the range of \(\operatorname{ad}s\) has a basis consisting of one vector in each root space for which \(\alpha(s)\ne 0\). The root spaces are independent and one-dimensional. The weight-space decomposition shows that \(\operatorname{ad}s\) kills the other spaces and acts by a nonzero scalar on each of the selected spaces.

The action of a Cartan vector \(x\) on this range is diagonal in the same basis. `det_adjointCentralizerTransverseAction_cartan` computes its determinant as the product of \(\alpha(x)\) over the roots with \(\alpha(s)\ne 0\).
