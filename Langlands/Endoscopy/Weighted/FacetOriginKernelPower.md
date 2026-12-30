# Powers of conjugated Galois translates of the reduction kernel

`Facet.galoisConjSections G σ a` acts on sections of the generic base change
of an affine group over a nonarchimedean local field `F`. In the coordinates
of `sectionsEquiv G` its formula is \(g\mapsto a\sigma(g)a^{-1}\). The
coefficient field \(K=F^{\mathrm{sep}}\) carries the spectral norm.

Let `M` be a `Chart.OriginModel`, and let \(p=\operatorname{char} k\).
`Chart.OriginModel.reduce_pow_eq_one_of_conj_galois` concerns two integral
sections \(x,y\) whose generic points correspond under this homomorphism.
If `M.reduce x = 1`, then `M.reduce y` is killed by some \(p^n\). The
conjugating point may be arbitrary. Integrality of \(y\) is a hypothesis.
The result allows one to compare the kernel of reduction with the kernel
of a reduction twisted by Galois and conjugation.

## Proof

The general comparison is `IntegralModel.kernel_pow_map` in
`Langlands.GroupScheme.IntegralModel.KernelPower`, used here with both
models equal to `M.model`. Write \(O\) for the valuation ring of \(K\). The proof adapts the
square-zero argument of `IntegralModel.CongruencePowers` to an ideal
chosen for \(x\). This avoids any discreteness assumption on the valuation.

1. Take finitely many algebra generators of the coordinate ring of the
   integral model. Their values at \(x\) and at the identity differ by
   elements of the maximal ideal, by the level-one coordinate criterion
   in `IntegralModel.CongruenceNeighborhoodBasisProof`. These differences
   together with \(p\) generate an ideal \(I=(d)\) in the maximal ideal,
   principal because a valuation ring is Bézout. Agreement modulo \(I\)
   extends to all coordinates by algebra generation.
2. For \(j\geq 1\) the map \(O/I^{j+1}\to O/I^j\) has square-zero kernel
   annihilated by \(p\). `Lie.affineKernel_pow_eq_one` sends a point in
   the corresponding group kernel to the identity by the \(p\)-th power.
   The coordinate criterion `section_mod_iff` for arbitrary ideals then
   gives by induction that every coordinate of \(x^{p^n}\) agrees with
   its identity value modulo \(d^{n+1}\).
3. Since \(\lVert d\rVert<1\), these powers converge to the identity in
   the topology of coordinate evaluation and hence on generic sections by
   `continuous_integralPointMap`. The spectral norm is invariant under
   \(\sigma\). The continuous coefficient map, continuous multiplication
   and `GaloisPointComparison.baseChangeCoeffContinuousMulEquiv` give
   continuity of `galoisConjSections`. Thus the generic points of
   \(y^{p^n}\) also tend to the identity.
4. Each original model coordinate is continuous on generic points by
   `continuous_coordinateAlgHom_apply_generic` and evaluates on an
   integral section as its original value included into \(K\). On the
   finite set of generators all the differences from the identity values
   eventually have norm less than one simultaneously. The same level-one
   criterion gives trivial reduction of \(y^{p^n}\), and the homomorphism
   property of `M.reduce` gives the claim.

This is an internal consequence of the coordinate, power and topology
results above and the residue identification in `FacetOriginModel`.
