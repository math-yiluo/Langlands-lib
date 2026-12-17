# Local coefficients on one complex line

`Langlands.Endoscopy.GenericIntertwining.LocalCoefficientAt` uses the convention
$C B=A$, with $B=\Omega(w\pi_z)(J_z f_z)$ and $A=\Omega(\pi_z)(f_z)$.
For determinant $-1$ in the full even orthogonal group the latter expression
is replaced by $\Omega(\epsilon\pi_z)(L(\epsilon)f_z)$. `LocalCoefficientGerm`
requires this scalar equation for all $z$ in some punctured neighborhood of $s$.
These definitions concern evaluations on one family of sections. An operator
identity requires the corresponding comparisons on enough such families.

`unique` compares two coefficients for which the same $A$ is eventually nonzero.
Since $CB=A$, also $B$ is eventually nonzero, and right cancellation applies.
`trans` multiplies successive equations when the intermediate evaluation agrees.
`continueOn` assumes meromorphicity of $C,A,B$ on a preconnected set. A germ
of equality gives infinite meromorphic order for $CB-A$ at one point.
Mathlib's identity principle for this order gives infinite order throughout
the set, hence an equality on a punctured neighborhood of each point.

Suppose $B=rR$ on a punctured neighborhood, where $R$ denotes the evaluation
using the normalized operator. If $Cr\to c$, $A\to a$ and $R\to b$ there,
`specialize` gives $cb=a$ by uniqueness of the limit of $(Cr)R$.
`specialize_one` takes $c=1$ and continuous $A,R$, and gives $R(s)=A(s)$.
No separate finite limits for $C,r,B$ are required. These lemmas do not
construct the meromorphic families or compute $c$.

## Source and scope

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§1.7 pp. 24–25, Theorem 1.8.1 p. 27, §2.1 p. 36 including Lemma 2.1.4,
and Proposition 2.1.7 p. 38. The punctured-germ formulation extracts the
scalar step in the reduction to Proposition 2.1.7 along a chosen complex line.
In several variables an application must justify restriction to that line.
