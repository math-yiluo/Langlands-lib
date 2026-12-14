# Compact support of column differences on a covered mirabolic group

In `Langlands.KazhdanPatterson.MirabolicRank`, let $C$ be a `Cover` of the mirabolic subgroup of $GL_{m+2}(F)$ over a nonarchimedean local field. Write $u(c)$ for `C.shift c`, the lift of the last column parametrized by $c\in F^{m+1}$. Let $\rho$ be a smooth complex representation upstairs and $\ell$ a linear functional fixed on a neighborhood of the identity.

`KPColumnDifferenceSupportStatement` asserts that for every group element $x$, column $d$ and vector $v$, the function

$$
c\longmapsto \ell\big(\rho(u(c))\rho(x)(\rho(u(d))v-v)\big)
$$

is locally constant and compactly supported.

## Proof

`kpColumnDifferenceSupport` adapts the linear mirabolic support argument in `AllField.Representation.Derivative.MirabolicMinusPairingTransferProof` using the conjugation identity for the lifted column. Smoothness of the vector gives local constancy since the column map is continuous. If $A_x$ denotes the linear part of $x$, the translated difference is the column difference by $A_x d$ on $\rho(x)v$. Choose a common open identity neighborhood fixing $\ell$ and $\rho(x)v$. Its projection is open, so the inverse image under the Levi embedding is a neighborhood of the identity. By `exists_mulVec_eq_add`, outside a compact lattice box some matrix in this neighborhood sends $c$ to $c+A_x d$. Lifting this matrix back to the common neighborhood and conjugating $u(c)$ gives equality of the two coefficient values.
