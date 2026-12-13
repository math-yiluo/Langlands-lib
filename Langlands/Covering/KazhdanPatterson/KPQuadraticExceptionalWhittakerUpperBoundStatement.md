# Whittaker multiplicity at most one for the dyadic double cover of GL₂

`KPQuadraticExceptionalWhittakerUpperBoundStatement` takes the upper bound in
Corollary II.2.6(b) of Kazhdan and Patterson for a local field `F` of
characteristic zero with `LocalField.residueNormalizedAbsoluteValue F (2 : F) ≠ 1`.
The degree and matrix size are both two. In the notation of Theorem I.3.5,
`N = 1` for every integral twisting parameter `c`. Indeed, after subtracting
`ρ`, the free vectors modulo two are the two orderings of the two distinct
residues. They form one orbit, hence give one image since the lattice contains
all even vectors. The corollary gives equality. Here only the inequality
`Module.rank ℂ (…) ≤ 1` is stated, without any nonvanishing assertion.

The hypotheses specialize `KPExceptionalWhittakerExistenceStatement` with
`n = 2` and `r = 1`. As there, the roots of unity condition is on the local
field. We take a primitive square root of unity, nonvanishing of the image of
2, the Hilbert norm residue pairing or its inverse as `H`, centrality of the
Steinberg kernel, and a character of this kernel taking the coroot defects
to the inverse pairing. The resulting `steinbergKPCocycle` has the prescribed
torus restriction `torusPairing H c`, taken as a hypothesis.

`KPQuadraticExceptionalWhittakerUpperBoundAtCover` quantifies over the local
splitting data, faithful coefficient character, principal series datum with
exceptional central character, lift of the longest permutation, Haar measure
on the lifted inversion subgroup, intertwiner realizing the standard integral,
and nontrivial unitary additive character. The space in the inequality consists
of the Whittaker functionals for this additive character on the image of this
intertwiner, the model for the exceptional representation used in
`KPExceptionalWhittakerExistenceAtCover`.

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), Corollary II.2.6(b), p. 127 (PDF p. 94), with the orbit count of
Theorem I.3.5, p. 79 (PDF p. 46). Source `kazhdan-patterson-1984-metaplectic-forms`,
SHA-256 `0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
