# The meromorphic local coefficient of the nonsplit group

`Langlands.Endoscopy.SU21.CoefficientStatement` is Proposition 2.7.4 of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§2.7, pp. 60–62, in meromorphic form. The registered source is
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

Let $E/F$ be a quadratic extension of finite extensions of $\mathbf Q_p$
with the module topology on $E$. Write $\eta$ for the quadratic
character of $F^\times$ with norm kernel. Choose a nontrivial unitary
additive character $\psi$ of $F$. Take self-dual measures on $F$, $E$
and $E_0$ for $\psi$, $\psi_E=\psi\circ\operatorname{Tr}_{E/F}$ and
$\psi\circ\beta$, respectively. For all continuous unitary characters
$\chi$ of $E^\times$ and $\mu$ of $E^1$, the statement identifies the
local coefficient as

$$
 C(s)=\epsilon_F(1/2,\eta,\psi)^{-1}
 \gamma_E(s,\chi\widetilde\mu^{-1},\psi_E)
 \gamma_F(2s,\chi|_{F^\times}\eta,\psi),\qquad
 \widetilde\mu(x)=\mu(x/\bar x).
$$

The central epsilon factor is `quadraticLambda`. There is no restriction
on ramification. The scalar is specified by `coefficientFactor` and the
coefficient property `IsLocalCoefficient` is defined independently of
this expression.

The property requires $C$ to be meromorphic and every induced vector to
lie on an entire section. Each such section $f$ must have a continued
intertwining image, represented by an entire numerator $j$ on the
reflected line and a denominator $d$ as in `IsContinuedImage`. For every
such pair and every shift $u$ with $\psi_E(u)\ne1$, write $\Omega$ for
`regularWhittaker` with this shift. The evaluated target
$B(s)=\Omega(j_s)/d(s)$ must be meromorphic. The defining equation is

$$ C(s)B(s)=\Omega(f_s). $$

`GenericIntertwining.LocalCoefficientGerm` requires this identity on a
punctured neighbourhood of every complex parameter. The uniqueness
assertion uses the same neighbourhoods. This formulation permits poles
without fixing values there. The pointwise determination on the strip
$0<\Re s<1/2$ is stated separately in `SU21.CoefficientStrip`.
