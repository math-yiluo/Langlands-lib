# Signed columns determine the real special orbit

For real weights $k$ on the $m$ ordinary planes, `EllipticClifford.signedOrbit z k` consists of the functionals $F$ with a spin element $a$ satisfying two conditions. Its vector matrix has normalized columns of signs $z$ in the sense of `EllipticCorner.Columns`. In this frame $F$ is represented via the Killing form by the Cartan element with entries `extend (scaled k)`, with zero on the distinguished plane. In particular this definition uses no real chart or square root.

For $m>0$ let $E$ complexify a real chart of signs $z$ and form parameter $d$. Take $\rho^2=d$ with conjugate $-\rho$ for even $m$ and $\rho$ for odd $m$. Then `specialOrbit_differential_eq` identifies the full real special orthogonal coadjoint orbit of `EllipticFrame.differential ρ E k` with `signedOrbit z k`. The weights may be arbitrary real numbers. The assertion does not require regularity and makes no claim of distinctness of the orbits for different signs.

## Proof

The forward inclusion is `move_columns` from `RealEllipticOrbitFrame`, which lifts the action on a functional and transports the normalized columns with it. For the reverse inclusion, write $A$ and $B$ for the vector matrices of two spin elements $a$ and $b$ with columns of the same signs. The inverse of $A$ is its transpose with both indices exchanged with their opposite axes. Consequently an entry of $BA^{-1}$ at $(i,j)$ is a sum over planes of

$$B_{i,+t}A_{j^*, -t}+B_{i,-t}A_{j^*,+t},$$

where $j^*$ denotes the opposite axis. The real structure permutes indices by an involution commuting with this exchange. Substituting the signed column equations for the two negative columns shows that the sum is fixed after conjugation and that permutation of the indices. The vector action preserves the form and has determinant one, proving `realSpecial_of_columns`.

Given $a$ witnessing membership in `signedOrbit`, orient the paired frame for $E$ by `realEllipticFrame` and lift it to $b$ by `covers`. The ordinary columns are unchanged by the orientation adjustment, so `differential_same` and `represents` give the same toral representative for the differential in frame $b$. Precomposing that differential with the action of $ba^{-1}$ now gives $F$. The real special matrix above realizes this precomposition in the definition of `specialOrbit`.
