# Weyl classes for even orthogonal Levi pairs

`Langlands.Endoscopy.ClassicalTits.Even.BasedStatement` specializes the two
transporter descriptions of `Frame.WeylRange` to even orthogonal groups of
dimension $2m+2$ over a p-adic field $F$. The parameter $d$ specifies the
binary plane. A square root $r$ of $d$ over a characteristic-zero extension $K$ specifies the
split coordinates. Both flags are arbitrary, including the two choices of
maximal isotropic extension when available.

In the special orthogonal group the parabolics are the standard parabolics
of the matrix model. In the full orthogonal group one can use any parabolic
data having the prescribed `fullM` as Levi. In both cases the transporter
condition concerns the **connected** Levis. The ambient special orthogonal
group requires even flip parity. The full group allows either parity.

For each pair, the signed actions allowed by the frame and satisfying
`Levi.Relative` parametrize the transporter modulo the connected source
Levi. The specified matrix for each action carries the upper triangular
and diagonal pair in the connected source Levi onto the pair in the target.
The transporter of pairs has the same parametrization modulo the diagonal
subgroup of the connected source Levi. These are the two descriptions of
the class and its representative $w_T$ in AGIKMS §1.7, pp. 23–24, with
the split coordinates of A.3, pp. 140–142. Transport of disconnected
Levis requires a separate component condition.
