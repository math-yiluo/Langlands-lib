# Integral support in the base Levi

For the local counts of Halleck-Dubé §16.1 and Lemmas 16.20–16.21,
`LocalLieFamily.mem_baseSupport_iff` characterizes support on the
original Levi. Write \(y_c\) for the endpoint of the chosen representative
of rational class \(c\). If \(N\) is an integral model of the Levi and
its inclusion into the ambient model is closed, then \(c\) lies in
`baseSupport` exactly when the set
\[
S_c=\{g\in M(F)\mid \operatorname{Ad}(g^{-1})y_c\in\operatorname{Lie}(N)(\mathcal O_F)\}
\]
is nonempty. Here the integral Lie algebra is viewed as a lattice in the
generic Lie algebra. The comparison identifies the original Levi with
the cell for `C.chartVector 0` by their common centralizer property.
Equivariance of the differential transports conjugation and the closed
immersion detects the integral lattice in the ambient group.

`CosetRepresentatives.exists_image` chooses a representative inside any
subset of a group for each double coset meeting it. Applying
`baseCosetCount_eq_card` to that choice proves
`baseCosetCount_eq_card_image`. For any stabilizer torus presentation
with translation image \(L\), the extended count is the cardinality of the
image `baseIntegralImage` of \(S_c\) in \(L\backslash M(F)/N(\mathcal O_F)\), with infinite
cardinality mapped to infinity.

Finally, `mem_baseSupport_iff_ne_zero` uses a toral model provided by the
integral pinning and a stabilizer torus for the endpoint. An integral
translate supplies a point of the image, so the sum of ones is nonzero.
Outside the support, `baseCosetCount_zero` applies. This equivalence concerns
the extended count before `toReal`, with no finiteness assumption on the image.
These are deductions from the definitions and the representative formula.
