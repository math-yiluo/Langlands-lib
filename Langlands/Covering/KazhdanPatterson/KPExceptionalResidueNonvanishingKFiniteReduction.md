# Nonvanishing of the exceptional residue on compact-finite sections

The argument uses the constant term of the exceptional residue in Kazhdan and Patterson,
*Metaplectic forms*, §II.1, p. 114. It adapts the implication in
`KPExceptionalResidueNonvanishingReduction` to sections finite under the preimage of the
standard archimedean compact subgroup. The nonzero section must belong to this smaller
space. Nonvanishing somewhere on the whole smooth space alone would leave this point open.

## The compact-finite implication

`KPExceptionalResidueNonvanishingKFiniteReduction` states the implication proved by
`kpExceptionalResidueNonvanishingKFiniteReduction`. Its three hypotheses are
`KPExceptionalGlobalKernelKFiniteStatement`, `KPEisensteinContinuationKFiniteStatement`
and `KPExceptionalLongIntertwinerNonvanishingKFiniteStatement`. Its conclusion is
`KPExceptionalResidueNonvanishingKFiniteStatement`.

The proof uses the covolume-one measure `adeleCovolumeHaar K` and the compactness of the
additive adelic quotient. The main argument is `exists_ne_zero_of_isKPExceptionalResidue_kFinite`.
It uses `mem_kpArchimedeanFiniteEisensteinSections` to pass between the submodule and the
conjunction of smooth section membership and compact finiteness.

For the given character $\omega$, take the continued operator at `Fin.revPerm` on the domain
$V(\omega)$ supplied by continuation. Reversal is its own inverse, so the height character
in the chamber formula has the required exponent $i \mapsto \nu(\operatorname{rev}(i))$.
Take the intersection of $V(\omega)$ with the given domain $U$ for the Eisenstein family.
Meromorphy evaluated at the zero section and the identity shows that both domains are open
and dense. Use `IsMeromorphicOn.restrict_domain` for both families on the intersection.
The limit defining the given residue $\theta$ still holds there by monotonicity of the
neighborhood filter within a set.

The kernel comparison now supplies a normalized long residue $\widetilde I$ on that same
domain. Choose a compact-finite section $f$ with $\widetilde I f \ne 0$ by the third
hypothesis. The implication $\theta f = 0 \Rightarrow \widetilde I f = 0$ gives the result.

## The smooth conclusion

The imported module `KPExceptionalResidueNonvanishingKFiniteStatement` proves the restriction theorem.
`kpExceptionalResidueNonvanishing_of_kFinite` takes the compact-finite nonvanishing statement
as its only input. Given the smooth data, restrict the chamber identity, meromorphy and the
residue limit to the compact-finite submodule, keeping the same family, domain and residue map.
The resulting witness belongs to the smooth section space by the first conjunct of its
membership proof. This argument needs no extension of a compact-finite continuation.
