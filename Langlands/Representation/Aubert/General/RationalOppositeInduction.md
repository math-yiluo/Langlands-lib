# Normalized induction from a standard parabolic and from its opposite

This module names the two normalized parabolic induction functors that occur in
the comparison of Aubert duality with parabolic induction (Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv 2410.13504 v3, Appendix B, Theorem B.2.3(5),
p. 159): induction `i_P` from a standard parabolic `P = M ⋉ U` and induction
`i_{P̄}` from its opposite parabolic `P̄ = M ⋉ Ū`, both from representations of
the same Levi factor `M`. It proves that both functors send finite-length
representations to finite-length representations. It states no comparison with
Aubert duality.

## Setting

The field `k : Type u` is any nonarchimedean local field (any characteristic),
`G` is any connected reductive group scheme over `k`, `i : T ⟶ G` is a maximal
split torus and `ν` a generic cocharacter, so that `SimpleRoot i ν` is the set of
simple relative roots, and `K` is any finite subset of it, the empty one
included. The rational points `RationalPoint k G.X` carry the canonical
`pointTopology`. Both definitions and both theorems fix, inside their
statements, the instances that the Library supplies for it: affineness and
smoothness of `G` from `hG`, the Hausdorff property of `k`
(`BruhatTits.localField_t2Space`), local compactness
(`rationalPoint_locallyCompactSpace`) and the nonarchimedean group structure
(`Plancherel.rationalPoints_nonarchimedeanGroup`). No topological property is a
hypothesis.

## The two functors

`canonicalStandardInductionFunctor hG i ν hi hν K` is the published
`normalizedInductionFunctor` on the semidirect decomposition
`parabolic i ν K = levi i ν K ⋉ unipotent i ν K` given by
`isSemidirectDecomposition_of_standardCocharacterStatement` with the published
theorem `standardCocharacter`, the unipotent radical being closed by
`canonicalStandardUnipotent_isClosed`.

For a cocharacter `ζ` with `IsStandardCocharacter i ν (rootSet i ν K) ζ`,
`canonicalOppositeInductionFunctor hG i ν hi hν K ζ hζ` is
`normalizedInductionFunctor` on the decomposition
`oppositeParabolic i ζ = levi i ν K ⋉ oppositeUnipotent i ζ` of
`opposite_isSemidirectDecomposition` (module `RationalOppositeParabolic`): the
dynamic parabolic and contraction subgroup of the inverse cocharacter
`ζ⁻¹`, whose centralizer is the same Levi `levi i ν K`. The unipotent part is
closed by `isClosed_oppositeUnipotent_localField`. In the source, `P̄` is the
parabolic opposite to `P` with respect to `M`; here it is realized as the dynamic
parabolic `P(ζ⁻¹)`, since `P = P(ζ)` for every standard cocharacter `ζ` of `K`.

Both functors go from `SmoothRep.{0, u, w} ℂ (levi i ν K)` to
`SmoothRep.{0, u, max u w} ℂ (RationalPoint k G.X)`; at `w = max (u + 1) v` the
target carrier universe is again `max (u + 1) v`.

## Finite length

`canonicalStandardInduction_preservesFiniteLength` proves
`SmoothRep.PreservesFiniteLength` for every `canonicalStandardInductionFunctor`;
it applies the published `standardInduction_preservesFiniteLength_of_dynamic` to
the published `dynamicInductionFiniteLength` (Renard, *Représentations des
groupes réductifs p-adiques*, VI.6.2).

`canonicalOppositeInduction_preservesFiniteLength` proves the same for every
`canonicalOppositeInductionFunctor`. The proof identifies the decomposition with
the dynamic decomposition of the inverse cocharacter `ζ⁻¹`: the parabolic and
unipotent parts agree by definition, and the Levi parts agree because
`standardCocharacter` identifies `standardLevi` with the centralizer of `ζ`,
which equals the centralizer of `ζ⁻¹` (`Dynamic.centralizer_inverseCocharacter`).
The published `normalizedInductionFunctor_preservesFiniteLength_of_eq` then
transfers `dynamicInductionFiniteLength` for `ζ⁻¹`.

The module does not prove that `P̄` is independent of the choice of `ζ`, nor any
relation between the two functors beyond their common source and target.
