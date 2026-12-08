# Conjugation of the integrated action and its trace

The test `conjugateManifoldTest I a⁻¹ f` sends \(x\) to \(f(a^{-1}xa)\). It is smooth by smoothness of the group operations and compactly supported because conjugation is a homeomorphism. The map `conjugateManifoldTestLinear` bundles this pullback using pointwise linearity.

For an inner-regular left Haar measure \(\mu\) on a locally compact group with its Borel structure, pushforward under \(x\mapsto a^{-1}xa\) scales \(\mu\) by Mathlib's modular factor at \(a\). Left translation preserves \(\mu\) and right translation by \(a\) supplies that factor.

Given a pushforward equality \(B_*\mu=c\mu\) for \(B(x)=a^{-1}xa\), changing variables in the integrated action gives \(c\,\pi(a)\pi(f)\pi(a^{-1})\). For trace-class \(\pi(f)\), trace cyclicity then gives \(c\,\operatorname{tr}\pi(f)\). In particular, conjugation that preserves the Haar measure also preserves the trace.
