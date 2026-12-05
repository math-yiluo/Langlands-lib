# Hecke Hom dimensions for irreducible representations

`FixedVectorsHeckeHomDimensionStatement` considers irreducible admissible
representations \(\pi,\tau\) over an algebraically closed field \(k\) of
characteristic zero. Fix a compact open level \(J\) such that \(\pi^J\ne 0\).
The dimension of \(\operatorname{Hom}_{H(J)}(\pi^J,\tau^J)\) is one when
\(\pi\) and \(\tau\) are equivalent and zero when they are inequivalent.
This is the Schur calculation used to pick out a finite part in the
automorphic multiplicity formula.

The proof uses `isSimpleModule_fixedVectors` for each nonzero fixed space.
An equivalence of the representations restricts to an equivalence on fixed
vectors. The naturality of the Hecke action, `fixedVectorsMap_heckeAct`, makes
that restriction Hecke-linear. Postcomposition with this equivalence identifies
the Hom space with the endomorphism space of \(\pi^J\).
Admissibility makes \(\pi^J\) finite-dimensional, so
`IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed` identifies its Hecke
endomorphisms with the scalars.

In the inequivalent case, every map to a zero target fixed space vanishes.
If the target fixed space is nonzero, Schur's lemma makes any nonzero map an
isomorphism of Hecke modules. `equiv_of_fixedVectors_equiv` would then
give an equivalence of the original representations. Thus the Hom space again
has only its zero element.
