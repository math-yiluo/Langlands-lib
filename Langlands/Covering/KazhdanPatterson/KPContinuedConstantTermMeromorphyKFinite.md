# Meromorphy of the continued Borel constant term for compact-finite sections

`kpContinuedConstantTermMeromorphyKFinite` proves
`KPContinuedConstantTermMeromorphyKFiniteStatement` for the Hilbert-symbol cover of
`GL_r` over a number field with compact adelic additive quotient. The rational lift
and the injective character of the coefficient group are as in
`KPContinuedConstantTermMeromorphyStatement`.

`KPContinuedConstantTermMeromorphyKFiniteProperties` gives the precise assertion for
the underlying cocycle data. Fix a genuine inducing character satisfying
`IsKPEisensteinCharacter` with real exponent \(l\). Let \(S\) consist of the sections in
`kpEisensteinSections` whose right translates under the preimage of the standard
archimedean compact subgroup span a finite-dimensional space. Suppose that for each
\(f\in S\), `Eis ν f` agrees with the Eisenstein series of the flat family through \(f\)
on the convergence chamber, and that for each \(g\), `Eis ν f g` is meromorphic in
\(\nu\) with holomorphy domain \(U\). Then for each such \(f,g\), the Borel constant term
of `Eis ν f` evaluated at \(g\) is meromorphic with the same holomorphy domain \(U\).
Here `IsMeromorphicOn` requires meromorphic data near every parameter and holomorphy
on an open dense set, which may be smaller than the maximal regular locus.

## Origin and proof

This is the meromorphy clause of the continued version of Kazhdan and Patterson,
*Metaplectic forms*, Proposition II.1.2 (p. 110), with continuation as in Theorem II.1.3
(p. 111). The analytic input is the finite central covering version in the Library
of Bernstein and Lapid, *On the meromorphic continuation of Eisenstein series*,
Theorem 2.3 (1) and the corollary of §8.6. Their paper treats linear groups.

1. Choose a smooth structure and a closed positive matrix embedding for the general
   linear group. Apply `kpCoverEisensteinInstance_of_cover` to `coverEisensteinTheorem`.
   Its first clause supplies a Fréchet continuation \(\Psi\) for this particular
   section using its compact finiteness.
2. Evaluate the local Fréchet representatives with the continuous linear maps
   `UniformGrowthFrechetSpace.evalCLM`. The gluing lemma
   `exists_isMeromorphicOn_of_local` gives one domain \(V\) for all these scalar
   evaluations. The identity theorem, applied in `eq_of_kpContinuations` on the
   intersection of the convergence chamber and the sufficiently regular parameters,
   identifies \(\Psi\) and `Eis` on \(U\cap V\).
3. Apply the local argument of `KPContinuedConstantTermMeromorphyProof`.
   `exists_uniformDenominator_of_frechet` gives a denominator with nonzero germ and
   a holomorphic numerator bounded uniformly on compact sets of the cover. The
   numerator identity extends by continuity to the part of \(U\) in the neighborhood.
   `regular_of_uniformDenominator` gives local uniform holomorphy there, including
   zeros of the denominator, and continuity and rational left invariance in the
   group variable.
4. Use a continuous compatible lift of the upper unipotent subgroup.
   `isMeromorphicOn_borelConstantTerm_of_locallyUniform` averages over a fundamental
   domain contained in a compact set. The local bounds allow averaging the
   holomorphic numerator near every parameter and the series itself throughout \(U\).
