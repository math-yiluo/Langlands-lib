# Integrated Schwartz action on a unitary Hilbert representation

For a fixed Hilbert vector \(w\), `coverSchwartzHilbertIntegral` maps a
Schwartz test \(f\) to the Bochner integral of \(g \mapsto f(g)\pi(g)w\).
The orbit is continuous, and unitarity identifies the integrand norm
with \(\|w\||f(g)|\). The unweighted zeroth Schwartz coordinate gives
integrability and bounds the operator by a continuous seminorm of \(f\).

This is the unitary case of the integrated Schwartz action in Bernstein–Krötz,
*Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5. The proof uses
`coverSchwartzWeightedNorm_integrable_and_eq` at weight zero for the lifted
algebraic scale.
