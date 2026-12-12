# The archimedean adelic general linear group

For a number field $K$ and $r\in\mathbb N$, the infinite adelic group has the model
\[
  \mathrm{GL}_r(\mathbb A_{K,\infty}) \simeq
  \prod_{v\text{ real}}\mathrm{GL}_r(\mathbb R)\times
  \prod_{v\text{ complex}}\mathrm{GL}_r(\mathbb C).
\]
`Langlands.Global.infiniteAdelicGLRealReductive K r` gives the Library's
`RealReductiveGroup` structure directly on `InfiniteAdelicGL K r`. Its
`toUnits_eq` identifies the realization with `archimedeanGLCoordinates K r`,
the multiplicative homeomorphism to the units of `ArchimedeanMatrix K r`.
The matrix topology is the real module topology by finite dimensionality.
Surjectivity gives the entire unit group as image and hull, so the set of
polynomial equations is empty and the image is open and stable under the adjoint.

## Origin and involution

Wallach, *Real Reductive Groups I* (1988), §2.1.1 and Examples 2.1.2 (1)
and (3), printed p. 42, gives the definition and the two local models.
For the complex group Wallach uses the real matrices commuting with a complex
structure. Here the complex matrix algebra itself is a real algebra, as in
`Langlands.Representation.RealReductive.Instances.GeneralLinear`. The adelic
construction takes the finite product of these local linear models with the
trivial covering. The statements include rank zero.

The involution is `AlgebraInvolution.ofStar`. The lemmas `dagger_real` and
`dagger_complex` identify its projections with transpose and conjugate
transpose respectively. `isPositive_ofStar_archimedeanMatrix` proves that
for $x\ne0$ the real trace of left multiplication by $x^*x$ is positive.
The inverse of `ArchimedeanGL.matrixPlaceCoordinates` assembles the place
matrices. The identities `assembleMatrix_one` and `assembleMatrix_mul` make
it a real algebra equivalence, and it preserves the star entrywise. Thus
`AlgebraInvolution.isPositive_iff_of_algEquiv` reduces positivity to the
product of the two families. `LinearMap.trace_prodMap'` adds their regular
traces. For the real family `trace_mulLeft_pi` sums the local traces, each
nonnegative and strictly positive on any nonzero component by
`isPositive_ofStar_realMatrix`. For the complex family the corresponding
result is `piConjTranspose_isPositive`. A zero family contributes zero, and
at least one family is nonzero. This also covers fields with only one kind
of infinite place.

## Cartan fixed points and scheme points

In the notation of Wallach §2.1.5, printed p. 44, the compact subgroup is
the fixed subgroup of the Cartan involution. In mixed coordinates `cartan_val`
gives $g\mapsto(g^{-1})^*$. For a unit $u$, the fixed point condition
$u^*u=1$ is equivalent to unitarity. Using
`ArchimedeanGL.mem_standardInfiniteCompact_iff_mem_unitary` gives
`infiniteAdelicGLRealReductive.maximalCompact_eq`, identifying the subgroup
with `standardInfiniteCompact K r`.

`Langlands.Global.GeneralLinearGroupPoints.infiniteRealReductive` uses the
same algebra and adjoint on `InfiniteAdelicGroupPoints` of the general linear
group scheme. Its realization first applies `infiniteHomeomorph K r` and then
the matrix realization. Injectivity of the latter proves
`infiniteHomeomorph_cartan`. Taking fixed points therefore gives the comap
of the matrix compact, which is exactly
`Langlands.Automorphic.GroupSchemeFunctions.generalLinearStandardInfiniteCompact K r`
by definition. This equality is `GeneralLinearGroupPoints.infiniteRealReductive.maximalCompact_eq`
in `Langlands.Global`.
