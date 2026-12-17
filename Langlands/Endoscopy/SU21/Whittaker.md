# The Whittaker functional from right translations

`Langlands.Endoscopy.SU21.WhittakerStatement` isolates the algebraic
uniqueness and integral comparison underlying the local coefficient on
p. 60 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §2.7, immediately before Proposition 2.7.4.
The registered source is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The compact difference below is a construction motivated by the two Bruhat
cells. It gives a separate formulation for each value of the parameter.

Take a quadratic extension $E/F$ of characteristic-zero nonarchimedean
local fields with the module topology on $E$, unitary inducing characters
$\chi,\mu$ and $s\in\mathbf C$. Fix a nontrivial continuous unitary
additive character $\psi_E$ and additive Haar measures on $E$ and the
trace-zero line. `IsWhittakerForm` asks for linearity on the induced space
$I=I(s,\chi,\mu)$ and the rule

$$
 \Omega(R_{n(b,c)}f)=\psi_E(b)\Omega(f).
$$

Here `rightN b c f` evaluates $f$ at $g n(b,c)$. Functionals are written
as functions on the ambient function space. Only their restrictions to
$I$ enter the linearity, equivariance, nonvanishing and uniqueness claims.

The statement asserts that there is a nonzero such form and that every
such form is a scalar multiple on $I$. Its normalization agrees with
`whittaker` whenever `WhittakerIntegrable` holds, meaning that every
inner integral converges absolutely and the resulting twisted function
of $b$ is integrable. For any $u$ with $\psi_E(u)\ne 1$ it also asserts
compact support on the open cell of $R_{n(u,0)}f-f$ and the formula

$$
 \Omega(f)=\frac{\operatorname{whittaker}(R_{n(u,0)}f-f)}{\psi_E(u)-1}.
$$

Indeed the two sections in the difference agree at the identity and
hence on the Borel. The sign in the denominator corresponds to translating
against $\psi_E(-b)$ in the integral. Holomorphy for varying sections is
a separate question.
