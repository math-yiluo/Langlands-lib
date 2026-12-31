# Minimality of cuspidal pairs under multiplication by the imaginary unit

`Langlands.RealReductive.ComplexCuspidalMinimalStatement` concerns a real reductive
realization `R` in an algebra `A` also equipped with a complex algebra structure.
It assumes that multiplication by $i$ preserves the Lie algebra and that
$(iX)^\dagger=-iX^\dagger$ for every $X\in A$. It asserts that every parabolic
pair `P` of `R` with `P.IsCuspidal` satisfies `P.IsMinimal`. Thus a self-adjoint
Lie algebra element commuting with the split part lies in that part.
No compatibility between the two algebra structures beyond the displayed
hypotheses is needed.

This internal criterion isolates the Lie algebra step of the complex principal
series argument in `ComplexClassicalTemperedStatements`. Its origin is
`ParabolicPair.exists_thetaStableCartan_splitPart` in `CayleyRankOneCartan`.
The split part of a cuspidal pair is the self-adjoint part of a Cartan subalgebra
stable under the Cartan involution. The Cartan is abelian and self-normalizing,
so multiplication by $i$ sends its skew-adjoint part into its self-adjoint part.
Commuting with the latter therefore implies commuting with the full Cartan.
