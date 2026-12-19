# A conductor-zero check at one quarter

`Langlands.Endoscopy.SU21.UnramifiedStatement` specializes Proposition
2.7.4 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §2.7, pp. 60–62, source `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The choice of trivial inducing characters and the evaluation at $1/4$
are a derived example.

Use a quadratic tower $E/F$ of $p$-adic fields with the module topology
and equal absolute ramification indices. Let $q$ be the residue cardinality
of $F$ and let $\psi$ have conductor zero. Use the self-dual measures on
$F$, $E$ and the trace-zero line for $\psi$, $\psi_E=\psi\circ
\operatorname{Tr}_{E/F}$ and $\psi\circ\beta$. The statement includes
$q_E=q^2$, conductor zero for $\psi_E$, the norm-kernel description of
$\eta(a)=(-1)^{\operatorname{ord}_F(a)}$, and $\lambda(E/F,\psi)=1$.

For $\chi=\mu=1$ the expected coefficient is `unramifiedFactor`, namely

$$
 \frac{1-q^{-2s}}{1-q^{-(2-2s)}}\cdot
 \frac{1+q^{-2s}}{1+q^{-(1-2s)}}.
$$

The first quotient uses the Euler factors for the trivial character on
$E^\times$. The plus signs in the second come from the value $-1$ of
$\eta$ on a uniformizer. The assertion gives the meromorphic coefficient
property and identifies this product with `coefficientFactor` pointwise
on $0<\Re s<1/2$.

At $s=1/4$, put $x=q^{-1/2}$. The second quotient is one and the first
is $(1-x)/(1-x^3)=1/(1+x+x^2)$. The statement also requires a tensor
section at this parameter, with the field Fourier transform supported
away from zero, whose Whittaker integral is one. The iterated Whittaker
integral after intertwining must converge and have value $1+x+x^2$.
