# Absolute convergence of the skew-line integral

`Langlands.Endoscopy.SU21.TraceConvergenceStatement F E` states the
convergence assertion at the beginning of the proof of Lemma 2.7.2 in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §2.7,
printed pp. 56–57. The registered PDF is `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

Let $E/F$ be a quadratic extension of characteristic-zero nonarchimedean
local fields, with the module topology on $E$ and Borel measurable spaces.
Finite dimensionality and separability are explicit. For any additive Haar
measure $dy$ on the trace-zero line $E_0$ and unitary quasicharacter $\chi$
of $E^\times$, `lineIntegral dy χ s` is
$$
 A(s,\chi)=\int_{E_0}\chi(1+y)|1+y|_E^{s-1}\,dy .
$$
The unit `shiftUnit y` is defined in [Bruhat](Bruhat.md). The absolute
value is residue-normalized and the power uses the exponential of the
exponent times the real logarithm. `lineIntegrand` is the function of $y$
under the integral sign.

The proposition requires integrability of this function and complex
analyticity of $A(\cdot,\chi)$ at each $s$ with $\Re(s)<1/2$. Analyticity
is included to justify continuation from the open strip in the proof of
the lemma. The same tail estimate there applies locally uniformly by
bounding the real part on a small closed disc in the half-plane.
Scaling the Haar measure by a positive real constant preserves these two
properties, so the self-dual normalization is only needed for the value
of the integral. The zero convention of the total Bochner integral has no
bearing on the asserted domain of convergence.
