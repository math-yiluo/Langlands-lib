# The norm character and the sign of the quadratic induction constant

`Langlands.Endoscopy.SU21.NormSignStatement` is a derived statement for
the quadratic character and the constant occurring in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §2.7, Proposition 2.7.4
and its proof, printed pp. 60–62. The registered source is
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The sign formulas below spell out consequences of quadratic local class
field theory and duality and scaling for Tate local constants.

Let $E/F$ be a quadratic tower of finite extensions of $\mathbf Q_p$ with
supplied topologies and the module topology on $E$ over $F$.
`IsNormSign E η` requires that the continuous character $\eta$ of
$F^\times$ be nontrivial, have square one and have kernel exactly
$N_{E/F}(E^\times)$, using `LocalClassField.normSubgroup`.
The assertion includes existence, uniqueness and unitarity of this sign.

For a nontrivial continuous unitary additive character $\psi$ of $F$
and self-dual $dx$, `quadraticLambda` uses the central local constant
$$
 L(\psi)=\epsilon_F(1/2,\eta,\psi,dx)
$$
from `LocalFactor.PadicAbelian.epsilon`. This is the quadratic convention
suggested by the decomposition of the induced trivial character as
$1\oplus\eta$. Its identification in the gamma induction identity on
p. 62 requires a separate result. The sign statement requires
$$
 L(\psi)\ne0,\qquad L(\psi)^2=\eta(-1),\qquad
 L(\psi(-\,\cdot))=\eta(-1)L(\psi).
$$
The last expression uses the same measure $dx$ and `ψ.scale (-1)`.
In particular the possible sign from changing the additive character
is visible even without choosing a generator for the norm quotient.
