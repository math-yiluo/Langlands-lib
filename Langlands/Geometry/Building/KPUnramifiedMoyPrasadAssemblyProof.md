# Assembly of the Moy–Prasad isomorphism over \(F^{\mathrm{ur}}\)

`Langlands.Geometry.Building.unramifiedMoyPrasadAssemblyStatement` proves
`Langlands.Geometry.Building.UnramifiedMoyPrasadAssemblyStatement` in
universe \(u\). It formalizes the assembly and compatibility step in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), proof of
Theorem 13.5.1 (1), printed pp. 475–476 (PDF pp. 506–507). The ordered
factor test, Lie grading and compatible piece homomorphisms are premises
of the proposition. [Lean proof](KPUnramifiedMoyPrasadAssemblyProof.lean)
[Statement](KPUnramifiedMoyPrasadQuotientStatements.md)

## Ordered factors and Lie pieces

Set \(K=F^{\mathrm{ur}}\), and let \(T\) be the torus centralizing the maximal
split torus in the building data. The type `Option B.IndivisibleRoot` indexes
the pieces. The index `none` gives \(j(T(K)_t)\) on the group side and
\(dj(\mathfrak t(K)_t)\) on the Lie side. An indivisible root \(a\) gives the
block \(U_{a,x,t}U_{2a,x,t}\) and the intersection of the model's Lie lattice
with `B.rootLieSpace a`. The block is already a subgroup by
`filtrationBlockSubgroup`, so `coe_assemblyPieceGroup` identifies the underlying
sets with `minimalCongruentFactorSet`.

A generic cocharacter has nonzero pairing with every relative root. Finiteness
of the relative roots gives separate finite enumerations of the indivisible
roots of each sign. `assemblyIndex` places the negative roots first, the torus
next and the positive roots last. The sign partition makes this index map
bijective, and forgetting indivisibility proofs gives `orderedIntegralIndex`.
Consequently `minimalCongruentMoyPrasad_exists_orderedFactors` gives the
ordered depth-\(r\) products, and `UnramifiedMoyPrasadOrderedFactorsStatement`
tests membership in depth \(s\) factor by factor. The commutator bound at depth
\(2r\) and \(s\le 2r\) give the commutative quotient used in the assembly.
[Ordered product](KPMinimalCongruentMoyPrasadProduct.md)
[Commutator bound](KPMinimalCongruentLocalProperties.md)

For each supplied model, the two conclusions of
`UnramifiedMoyPrasadLieGradingStatement` identify the torus Lie piece with
the intersection with the zero weight space and express the Lie lattice as
the supremum of all the Lie pieces. `exists_sum_of_mem_iSup` writes each
lattice element as a sum using the finite enumeration.

## Independence and compatibility

`eq_zero_of_sum_mem_assemblyPieceWeight` uses the internal decomposition of
the actual Lie algebra into character weight spaces for the split torus.
The zero piece is supported on \(\{0\}\). The root Lie space in Lean is
the span of the weight spaces along the positive integral ray of \(a\),
which is the space \(\mathfrak g_a+\mathfrak g_{2a}\) in the statement's
root-block convention. The generic cocharacter excludes zero from every
such ray. The opposite factor pairs of the building data give disjoint rays
for distinct indivisible roots through
`disjoint_cyclicTail_indivisibleRoots`. Grouping the independent weight
spaces over these disjoint sets proves independence of the enumerated
pieces. [Split torus weight decomposition](../../GroupScheme/Torus/WeightDecomposition.md)
[Disjoint root rays](../../GroupScheme/Rational/RootRayFromFactorPairs.md)

The torus and root homomorphisms give the single family `assemblyPieceHom`.
Compatibility sends the torus piece into the torus piece and a root piece
into the block for the supplied output root. Surjectivity of `assemblyIndex`
places that output in the finite family. The abstract assembly then gives
a surjective homomorphism from \(G(K)_{x,r}\) to the additive quotient
with kernel \(G(K)_{x,s}\) as a subgroup of \(G(K)_{x,r}\). Its compatibility
holds for every pair \((\rho_i,\ell_i)\) and every representative of the
Lie class. [Quotient assembly](MoyPrasadPieceAssembly.md)
