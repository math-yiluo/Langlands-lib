# The value of the integral over the trace-zero line

`Langlands.Endoscopy.SU21.TraceIdentityStatement` states Lemma 2.7.2 of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §2.7,
printed pp. 56–57. The registered source is `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

Let $E/F$ be a quadratic tower of finite extensions of $\mathbf Q_p$
with supplied topological data and the module topology on $E$ over $F$.
Use a nontrivial continuous unitary additive character $\psi$ of $F$,
$\psi_E=\psi\circ\mathrm{Tr}_{E/F}$, and the self-dual measures on
$F,E_0,E$ for $\psi,\psi\circ\beta,\psi_E$ respectively. For a unitary
character $\chi$ of $E^\times$ put $\chi_0=\chi|_{F^\times}$.
The assertion is absolute convergence, analyticity and the identity
$$
 \int_{E_0}\chi(1+y)|1+y|_E^{s-1}\,dy =
 \chi(2)|2|_E^{s-1/2}
 \frac{\gamma_F(2s,\chi_0,\psi)}{\gamma_E(s,\chi,\psi_E)},
 \qquad \Re s < 1/2 .
$$
The integral is [lineIntegral](TraceIntegral.md). Each gamma factor is
`TateRecovery.tateGamma`, using the indicated field measure, character and
ordinary Tate functional equation convention of [TateStrip](../TateStrip.md).

The equality is pointwise wherever the denominator is nonzero. Every
point of the half-plane has a punctured neighborhood on which the
denominator is nonzero and the equality holds. The analytic integral therefore
gives the removable value of the quotient with its prefactor, including
when both gamma factors vanish. This specifies the continuation from the
strip $0<\Re s<1/2$ of the [Fourier identity](TraceFourier.md) without
assigning a value to a formal $0/0$.
