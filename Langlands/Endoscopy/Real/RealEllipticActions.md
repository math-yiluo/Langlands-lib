# Real and diagram actions on the spin model

`EllipticClifford.Symmetry.onSpin` lifts the scalar and axis operations of `RealEllipticSymmetry` to an automorphism of the spin group. For a symmetry with scalar part $s$ and axis permutation $p$, transport the vector matrix by
$$
  M'_{ij}=s(M_{p(i),p(j)}).
$$
Simultaneous reindexing leaves the determinant unchanged and applying $s$ to all entries applies $s$ to the determinant. Thus determinant one is preserved. Reindexing the sum defining matrix multiplication on a vector gives $M'Tx=T(Mx)$ for $T(x)_i=s(x_{p(i)})$.

Transport the Clifford unit by `onCl`. The grade involution and reversion formulas preserve evenness and reversion norm one. Applying `onCl` to the intertwining equation on $Tx$ and using $T^2=1$ proves the required intertwining on $x$. Since the Clifford unit determines the spin lift, the ring map identities give multiplicativity and involutivity, as well as commutation for commuting scalar and permutation parts. A shear from $j$ to $i$ with parameter $z$ maps to the shear from $p(j)$ to $p(i)$ with parameter $s(z)$. Induction on products of shears then gives stability of each subgroup for a preserved degree.

`onLie` uses the same matrix formula. Opposition commutes with the permutation, so skewness is preserved. `diagramSymmetry` exchanges the last two axes and fixes scalars. `realSymmetry` conjugates scalars and exchanges these same axes precisely when $m$ is even. Both axes have degree zero. The theorem `actions` verifies `EllipticVector.Actions` with these commuting automorphisms, their Lie algebra maps, and the shears for the two opposite gradings.
