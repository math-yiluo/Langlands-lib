# Test sections detecting the local coefficient

`Langlands.Endoscopy.SU21.TestSectionStatement F E` records the opening
construction and final choice of tests in the proof of Proposition 2.7.4
of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§2.7, printed pp. 60–62. The registered source is `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

For a quadratic extension $E/F$ of characteristic-zero nonarchimedean
local fields use the module topology and Borel structures. Finite
dimensionality and separability are explicit. Take a nontrivial continuous
unitary additive character $\psi$ of $F$ and the self-dual measures for
$\psi_E=\psi\circ\mathrm{Tr}_{E/F}$ on $E$ and $\psi\circ\beta$ on $E_0$.

For all $s\in\mathbf C$, unitary $\chi,\mu$ on $E^\times,E^1$ and
Schwartz–Bruhat functions $\varphi,h$ on $E,E_0$, `IsTestSection` means
membership in [the induced space](Induced.md) and the identity
$$
 f(\widetilde w^{-1} n(b,c))=\varphi(b)h(c).
$$
The statement asserts existence and uniqueness and gives the actual
Whittaker integral $\Omega(f)=\widehat\varphi(-1)\widehat h(0)$, with the
positive Fourier transforms. This part allows arbitrary tensor data.
The extra Fourier support condition in the source enters in the choice of
nonvanishing tests. The statement requires that one can choose
$\varphi,h$ with $\widehat\varphi$ compactly supported away from zero
and $\widehat\varphi(-1)\widehat h(0)\ne0$, independently of $s,\chi,\mu$.
