# Picard torsion specialization for a regular model

`modelClosedFibre` is the pullback of a scheme over a local ring to the
spectrum of the quotient residue field. `modelClosedFibreHom` and
`modelClosedFibreι` are the projections to the residue field spectrum
and to the total scheme. The ideal sheaf `nilradical` cuts out the
reduced closed fibre.

Let \(R\) be a discrete valuation ring with fraction field \(K\)
and residue field \(k\). Let \(X\) be a regular proper flat model of
a smooth proper geometrically connected curve over \(K\).
`RegularModelPicardTorsionSpecializationStatement` says that the
pullback homomorphism
\(\operatorname{Pic}(X)\to\operatorname{Pic}((X_k)_{\mathrm{red}})\)
is injective on the subgroup of classes killed by a positive integer
\(h\) whose image in \(k\) is nonzero.

The source is the Stacks Project, *Semistable Reduction*, version
`ed88ff78`, literature ID `stacks-project-ed88ff78-semistable-reduction`,
SHA-256 `4e0302b02650015a5dae9fb1abb49656feb41326a66294098daecc736ea87b0c`.
The model and its special fibre are defined in Section 8
(tag 0C2R, p. 33). Lemma 13.4 (tag 0CAE, pp. 49–50) is the
injectivity assertion. Its Situation 9.3 concerns a smooth projective
curve with global functions \(K\). A smooth proper geometrically
connected curve over \(K\) has these properties.
