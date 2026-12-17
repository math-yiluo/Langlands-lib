# The Fourier identity before applying Tate's functional equation

`Langlands.Endoscopy.SU21.TraceFourierStatement` is the equality between
the first and last expressions in the last calculation of the proof of
Lemma 2.7.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §2.7, printed p. 57. The registered source is
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

Take a quadratic extension $E/F$ of finite extensions of $\mathbf Q_p$.
The fields have separately supplied topological data, compatible scalar
maps and the module topology on $E$ over $F$. Put
$\psi_E=\psi_F\circ\operatorname{Tr}_{E/F}$ for a nontrivial continuous
unitary additive character $\psi_F$. The additive Haar measures $dx,dy,dz$
on $F,E_0,E$ are self-dual for $\psi_F,\psi_F\circ\beta,\psi_E$ as in
[TraceMeasure](TraceMeasure.md). Hats denote the positive Fourier
transforms with those measures. For a unitary character $\chi$ of
$E^\times$, `restrictChar` forms $\chi_0$ by composition with the
inclusion $F^\times\to E^\times$.

For $0<\Re s<1/2$ and arbitrary Schwartz–Bruhat functions $\phi$ on $F$
and $\varphi$ on $E$, the assertion is
$$
\begin{aligned}
 &|2|_E^{1/2} Z_F(2s,\chi_0,\phi) A(s,\chi)
          Z_E(1-s,\chi^{-1},\widehat\varphi) \\
 &=\chi(2)|2|_E^s Z_E(s,\chi,\varphi)
          Z_F(1-2s,\chi_0^{-1},\widehat\phi).
\end{aligned}
$$
Here $A$ is [the integral over the trace-zero line](TraceIntegral.md).
`PadicAbelian.zeta` integrates $f(x)\xi(x)|x|^{t-1}$ against the indicated
additive measure and sets the integrand to zero at zero. This statement
specifies the identity of integrals. The absolute convergence of $A$ and
of the individual Tate integrals is a separate analytic assertion. In
particular the equality does not assert absolute convergence after
expanding both Fourier transforms into a multiple integral.
