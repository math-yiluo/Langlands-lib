# The coefficient on the open strip

`Langlands.Endoscopy.SU21.CoefficientStripStatement` gives the pointwise
form of Proposition 2.7.4 in the strip used in its proof. See Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §2.7,
pp. 60–62, source `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

Let $E/F$ be a quadratic extension of $p$-adic fields with the module
topology. Use the self-dual measures for $\psi$ on $F$, the trace pullback
$\psi_E$ on $E$ and $\psi\circ\beta$ on the trace-zero line. For unitary
$\chi$ on $E^\times$ and $\mu$ on $E^1$ put
$\xi=\chi|_{F^\times}$ and $\kappa(x)=\chi(x)\mu(x/\bar x)^{-1}$.
Let $\eta$ be the quadratic character with norm kernel. `coefficientFactor`
is evaluated at these three multiplicative characters to give

$$
 C(s)=\lambda(E/F,\psi)^{-1}\gamma_E(s,\kappa,\psi_E)
          \gamma_F(2s,\xi\eta,\psi),\qquad
 \lambda(E/F,\psi)=\epsilon_F(1/2,\eta,\psi).
$$

For $0<\Re s<1/2$ the statement asserts $C(s)\ne0$. For each $u$ with
$\psi_E(u)\ne 1$, a complex number $c$ satisfies

$$c\,\operatorname{regularWhittaker}_u(J(s)f)=\Omega(s)f$$

for every vector in $I(s,\chi,\mu)$ if and only if $c=C(s)$. The source
and $J$ are the integrals of `SU21.Induced`. The reflected functional uses
the difference in `SU21.Whittaker`. This order of multiplication agrees
with `GenericIntertwining.LocalCoefficientAt`. In particular taking the
reciprocal of the multiplier in the evaluation of $\Omega(Jf)$ on p. 62
puts the inverse lambda factor in the coefficient. No unramifiedness
condition occurs.
