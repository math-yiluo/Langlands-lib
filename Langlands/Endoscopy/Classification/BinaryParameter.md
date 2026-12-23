# Split binary parameters and their two weights

Fix a nonarchimedean local field $F$ of characteristic zero in the `PadicField` model and a reciprocity candidate $e$. Write $q_e$ for the corresponding projection from $W_F$ to $F^\times$. The description is relative to $e$. It applies in particular to the geometric normalization.

For the full split binary orthogonal group, `BinaryWeight F e ψ χ` means that the standard class of $\psi$ admits a representative acting at every $((w,d),a)$ by

$$
\begin{pmatrix}\chi(q_e(w)) & 0 \\ 0 & \chi(q_e(w))^{-1}\end{pmatrix}.
$$

Here $\chi$ is a continuous complex character of $F^\times$. The two special linear factors are the Deligne and Arthur factors.

`BinaryParameterStatement` asserts that every such parameter is both tempered and co-tempered and admits a weight. Each weight has absolute value one, and every other weight is either the same character or its inverse. For every representative of the class, the trace on the Weil group in `wdCoordinates` is the sum of those two values. The sum includes both terms when the character is self-dual. This is a description of the parameter, leaving the assignment of packet occurrences and their component characters separate.

## Origin

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §1.5, pp. 19–20, give the boundedness, sign and determinant conditions used here. For `Index.splitEven 1` these impose a symmetric invariant form and determinant one on the standard two-dimensional representation. Example 4.4.1, p. 89, singles out the binary group with split identity torus. The rank-one description follows by choosing a hyperbolic basis over the complex numbers and descending the first weight through the Weil abelianization.
