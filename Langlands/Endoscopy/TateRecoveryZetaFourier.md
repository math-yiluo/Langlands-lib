# The translated Tate integral as a Fourier transform

`Langlands.Endoscopy.TateRecovery.zetaFourier` proves
[`ZetaFourierStatement`](TateRecoveryStatement.md). Let $F$ be a nonarchimedean
local field of any characteristic with the Borel structures on $F$ and
$F^\times$. Fix a nontrivial continuous unitary additive character $\psi$,
a self-dual Haar measure $\mu$, a continuous unitary character $\chi$ of
$F^\times$ and a Schwartz–Bruhat function $\varphi$ whose Fourier transform
has compact support disjoint from zero. For every $s\in\mathbb C$ put

$$
\Phi(0)=0,\qquad
\Phi(x)=\widehat\varphi(x)\chi(x)^{-1}|x|_F^{-s}\quad (x\ne 0).
$$

For $\varphi_b(y)=\varphi(y+b)$ and every $b\in F$, both integrals in

$$
Z(1-s,\chi^{-1},\widehat{\varphi_b})
=\int_{F^\times}\widehat{\varphi_b}(x)\chi(x)^{-1}|x|_F^{1-s}\,d^\times x
=\int_F \psi(x(-b))\Phi(x)\,d\mu(x)
=\widehat\Phi(-b)
$$

converge absolutely. The functions $\Phi$ and $\widehat{\varphi_b}$ are
Schwartz–Bruhat with support away from zero. The function of $b$ given by
the Tate integral is also Schwartz–Bruhat.

This is the inner integral in the proof of Lemma 2.7.1 of Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §2.7,
printed pp. 55–56 (registered PDF `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The [definitions](TateRecovery.md) use the positive Fourier kernel of p. 55
and $d^\times x=|x|_F^{-1}d\mu(x)$ of p. 56.

## The test functions

By [`scalarFourierClosure`](../HarmonicAnalysis/ScalarFourierClosureProof.md),
self-duality gives a Schwartz–Bruhat function agreeing pointwise with the
Fourier integral of each test function. In particular $\widehat\varphi$
is locally constant. Whenever $\widehat\varphi$ vanishes, so does $\Phi$.
Taking closures of the nonzero loci gives inclusion of topological supports.
Thus the support of $\Phi$ is a closed subset of a compact set disjoint from
zero. In particular $\Phi$ vanishes on a neighborhood of zero.

On $F^\times$, `auxiliary_coe` identifies $\Phi$ with `tateIntegrand` at
$\chi^{-1}$ and $-s$. The [unit group](../Group/GL/LocalFieldTopology.md)
is locally compact and totally disconnected. By
[van Dantzig's theorem](../Topology/LocallyProfiniteProof.md) its open
subgroups form a neighborhood basis at the identity. Hence a
[continuous complex character](../Representation/Twist/ContinuousCharacterProof.md)
is locally constant there and on every coset of its open kernel.
The [normalized absolute value on units](../Representation/Plancherel/FieldUnitsTopologyProof.md)
is locally constant, so composing it with $r\mapsto\exp(-s\log r)$
preserves local constancy for all $s$. The product is therefore locally
constant on $F^\times$. The open embedding $F^\times\hookrightarrow F$
transfers this property to every nonzero point of $F$. Together with
vanishing near zero this proves local constancy on $F$. Continuity and
compact support give integrability of $\Phi$ against $\mu$.

The [translation theorem](TateRecoveryTranslation.md) gives a test function
$\varphi_b$ and the identity
$\widehat{\varphi_b}(x)=\widehat\varphi(x)\psi((-b)x)$.
Fourier closure applies to $\varphi_b$, and the same support inclusion
argument applies to $\widehat{\varphi_b}$.

## Moving the density and recovering the sign

`translatedZeta_comparison` applies
[`tateIntegral_to_additive`](TateRecoveryPadicZeta.md), which works over
any nonarchimedean local field. Moving the density into the integrand
changes the exponent to $(1-s)-1=-s$. By the translation identity and
$(-b)x=x(-b)$, the new integrand on the units is precisely
$\psi(x(-b))\Phi(x)$. Its extension to $F$ has value zero at zero.
The comparison gives equality of integrals and equivalence of integrability.
[`fourierIntegrand_integrable`](../HarmonicAnalysis/Basic.md) applied to
$\Phi$ at $-b$ proves the additive integrability and hence the multiplicative
one. Compact support away from zero makes this argument independent of
any bound on $\operatorname{Re}(s)$, and continuity of $\chi$ suffices
without using its unitary bound.

Finally, Fourier closure applied to $\Phi$ gives the test function
$\widehat\Phi$. Precomposing with the homeomorphism $b\mapsto-b$ preserves
local constancy and compact support. The pointwise identity above therefore
proves the test function assertion for `translatedZeta`.
