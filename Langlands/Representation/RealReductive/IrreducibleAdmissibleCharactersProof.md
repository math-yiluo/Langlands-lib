# Central and infinitesimal characters of irreducible admissible representations

## Central character

The lemma `topologicalClosure_inf_kFiniteVectors` applied to the whole space
gives density of the \(K\)-finite vectors. Nontriviality of the Fréchet space
then gives a nonzero \(K\)-finite vector. Admissibility transfers to the
\(K\)-finite subspace because composing with its inclusion injects each space
of intertwiners into the corresponding space for the original action.
Each orbit map on the \(K\)-finite subspace takes values in a finite-dimensional
Hausdorff orbit span. Restricting an algebraic linear functional to that span
makes the resulting scalar orbit map continuous.

Every continuous operator commuting with the action restricts to an endomorphism
of the \(K\)-finite subspace commuting with \(K\). The compact-action eigenvector
lemma `InfinitesimalCharacter.exists_eigenvector_of_commute` gives an eigenvalue
and a nonzero eigenvector on that subspace. The eigenspace in the Fréchet
space is the kernel of a continuous linear map. Commutation makes it \(G\)-invariant,
so topological irreducibility makes it the whole space. This proves
`hasScalarCommutantLC_of_admissible`.

The action of the centre therefore consists of scalar operators. Evaluating at a
fixed nonzero vector shows that the scalars are nonzero and multiplicative.
The map sending a scalar to its multiple of that vector is a topological
embedding, so continuity of the orbit map gives continuity of the character
into \(\mathbb C^\times\). The same proof gives a continuous character for any
continuous homomorphism with central image acting in a nonzero representation
with scalar commutant.

## Infinitesimal character

For any supplied Harish-Chandra module, the irreducibility comparison in
`admissibleFiniteVectorsSmooth` gives an irreducible
\((\mathfrak g_{\mathbb C},K)\)-module. Composing with its
inclusion into the Fréchet space again transfers admissibility. The
Harish-Chandra module conditions supply finite-dimensional \(K\)-orbit spans
and continuity of scalar orbit maps.

The enveloping action of a central element commutes with the Lie algebra
action. The covariance identity relating the \(K\)-action to the adjoint
action holds on the Lie algebra generators by the Harish-Chandra module
condition and extends to the enveloping algebra by induction on its
generators, sums, and products. Thus an adjoint-fixed central element also
commutes with \(K\). Schur's lemma in `AdmissibleGKSchur` makes its action a
scalar. The theorem `innerTypeEnvelopingCenter` supplies adjoint invariance for every
central element under the inner-type hypothesis.

## Sources

Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations
of Reductive Groups*, 2nd ed. (2000), 0.2.4–0.2.7, printed pp. 3–4, gives the
irreducibility comparison and the character assertions. Source
`borel-wallach-2000-continuous-cohomology-2nd-ed`, PDF SHA-256
`05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.
Wallach, *Real Reductive Groups I* (1988), 0.5.2–0.5.3, printed p. 11,
gives the algebraic scalar argument, and 3.4.1, printed p. 82, gives the
invariance of the enveloping centre under inner type. Source
`wallach-1988-real-reductive-groups-i`, PDF SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
