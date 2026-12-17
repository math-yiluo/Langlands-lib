# Quadratic induction of Tate gamma factors

`Langlands.Endoscopy.SU21.GammaInductionStatement` states the property
of the lambda factor used in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §2.7, proof of Proposition 2.7.4, printed p. 62,
registered as `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

Take a quadratic extension $E/F$ of finite extensions of $\mathbf Q_p$
with the indicated field topologies and the module topology on $E$ over $F$.
Write $\eta$ for the nontrivial quadratic character with kernel
$N_{E/F}(E^\times)$. For a nontrivial unitary additive character $\psi$ of
$F$, take self-dual measures on $F$ and $E$ for $\psi$ and
$\psi_E=\psi\circ\operatorname{Tr}_{E/F}$, respectively. For every
continuous unitary character $\xi$ of $F^\times$ the assertion is

$$
 \epsilon_F(1/2,\eta,\psi)\,
 \gamma_E(t,\xi\circ N_{E/F},\psi_E)
 =\gamma_F(t,\xi,\psi)\,\gamma_F(t,\xi\eta,\psi).
$$

Here `quadraticLambda` takes the central epsilon value with the specified
self-dual measure. `localNorm` is the field norm on units. All three gamma
factors use `TateRecovery.tateGamma`. The equation holds pointwise for
$0<\Re t<1$ and on a punctured neighbourhood of each complex parameter.
The latter formulation compares the meromorphic expressions without
prescribing values at poles. The application on p. 62 has $t=2s$ and
$\xi=\chi|_{F^\times}$. There is no unramifiedness condition.
