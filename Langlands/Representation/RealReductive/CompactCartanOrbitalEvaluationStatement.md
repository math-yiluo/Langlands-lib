# Evaluation of the smooth compact Cartan integral

`CompactCartanOrbitalEvaluationStatement R` isolates the compact Cartan term
of the identity limit in Wallach, *Real Reductive Groups I*, §§7.6.1–9,
printed pp. 254–259. Assume a connected full group of inner type. Fix a
compact Cartan, a positive system enumerated without repetitions, and a Haar
measure on the zero group. For every function $f$ that is Schwartz on the
zero group and has vanishing regular split orbital integrals there, suppose
$E$ is smooth on the Cartan algebra and agrees on regular exponentials with
the full conjugation integral multiplied by
$e^\rho\prod_{\alpha>0}(1-e^{-\alpha})$. The statement requires the product
of the listed real coroot derivatives at zero to give $c f(1)$ for some
nonzero $c$ independent of the Iwasawa coordinates, $f$ and $E$.

This is the local evaluation assertion with smoothness and the absence of
more split contributions explicit as hypotheses. It is stated here, separately
from the existence of the extension. The normalization allows for the compact
Cartan volume relating quotient measure to full Haar measure and the fixed
conversion of complex root directions to real trace-dual vectors for their
imaginary parts. No explicit value for $c$ is imposed.

`cuspidalIdentityLimit_of_orbitalEvaluation` proves the reduction of
`CuspidalIdentityLimitStatement` to this statement, the smooth extension
principle `CompactCartanOrbitalSmoothExtensionStatement`, and the vanishing
assertion for groups without compact Cartans. For the connected conclusion,
choose a positive system and list by `exists_positiveSystem_word`. The
vanishing on more split Cartans follows from the translated constant terms
by `IsFullGroupCuspForm.hasVanishingSplitOrbitalIntegrals`. Apply smooth
extension and then `AgreesWithCompactCartanIntegral.descend` for the torus
function and negative half-sum formula. The full conjugation measure is
unchanged throughout. Multiplication by $(-1)^{|\Delta|}$ commutes with the
iterated derivative, so the resulting common constant is $(-1)^{|\Delta|} c$,
still nonzero. The vanishing assertion is used directly for the other
conclusion, with no connectedness hypothesis.
