# Computing the degree in dual Witt coordinates

`VirtualDatum.frameDegree` proves `FrameDegreeStatement`.
Write $\varphi$ for the integral pullback by the homomorphism of
$p$-divisible groups induced by the isogeny, and $l$ for `weilDualLift`.
By `FiniteDieudonneRealization.isogenyIndex`, $\varphi$ is injective
and the length of its cokernel gives the valuation of the isogeny degree.
The map $l$ is an integral linear equivalence from the dual of the
source module onto the module for the dual abelian scheme.
Hence $\psi=\varphi\circ l$ is injective with the same image as $\varphi$.
Apply `wittOrder_matrix_eq_index` to $\psi$ using the dual basis and the
original Witt basis, in this order.

The resulting integral matrix maps entry by entry to the matrix in the
statement. Indeed the dual of the extended basis consists of extensions
of the dual functionals, as one checks by evaluation on $1\otimes x$.
`extendDualLift_baseChange` and `VirtualDieudonne.pull_ofHom` then reduce
one entry of the frame operator to the corresponding coefficient of
$\psi$ mapped into the Witt fraction field. Mapping the determinant along
this injection preserves its nonvanishing and gives the required order.
