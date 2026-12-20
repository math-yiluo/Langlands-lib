# The signed operator on the last quotient

In the comparison on the nonsplit extension in the proof of AGIKMS Proposition 4.5.2, one needs an operator on the middle term and two scalar identifications on its irreducible constituents. This module gives the descent and detection argument for a `TraceDiagram`, including the sign in the Euler trace. It applies to the `traceDiagram` of a signed GL cut complex.

Let $q:C_m\to Y$ be a surjective intertwiner whose kernel is the space of incoming boundaries. Assume exactness in the preceding degrees, as in `Resolves`. Let $L_i$ be the operators commuting with the differentials. Then `Resolves.signedOp` is the endomorphism $D$ of $Y$ determined by

$$D(qv)=(-1)^m q(L_m v).$$

The definition uses a linear section. `op_quotient` makes the right hand side independent of the lift, so `signedOp_apply` holds for every $v$. In particular, the formula at $m=0$ uses no incoming differential. If $L_m$ intertwines a twist, `twists` shows that $D$ intertwines the same twist by lifting each vector. For a second such quotient in the same degree, a map between the degree spaces commuting with the degree operators and lifting an intertwiner $f$ of quotients gives $D'f=fD$ by `natural`. This requires no irreducibility or splitting of the quotient representations.

For a totally disconnected locally compact Hausdorff group with Borel measurable space, use a single Haar measure $\mu$ on the group. For admissible $Y$, `trace_signedOp` equates the alternating trace through $m$ to the twisted distribution of $D$. In `alternating_eq` the terminal action induced by $L_m$ is $(-1)^m D$, and the two signs cancel.

Suppose $Y$ is irreducible admissible, and $L_m$ and an invertible operator $A$ on $Y$ intertwine the same continuous involution. If the alternating trace equals $\beta$ times the twisted distribution of $A$ on all Schwartz–Bruhat tests, `signedOp_eq_of_trace` proves $D=\beta A$. Indeed $A^{-1}D$ is an intertwining endomorphism, hence scalar by admissible Schur. The involution preserves arbitrarily small compact open subgroups. Twisted character interpolation for the single representation gives a test on which the distribution of $A$ is one. Evaluating the trace identity there identifies the scalar. This argument does not require the scalar to be nonzero.

The calculation is derived from the terminal quotient and distribution identities of `TerminalSign` and `EulerTrace`. Its application requires the degree maps, the terminal representations and the relevant trace identities. For the application see Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`, pp. 94–96, especially the two twisted actions on p. 95.
