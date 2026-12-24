# Proof of the reduction of the realization of matrix L-group isomorphisms

`dualIsomorphismRealizationReduction` proves `DualIsomorphismRealizationReductionStatement` ([`DualIsomorphismRealizationReduction`](DualIsomorphismRealizationReduction.md)). That statement says that the conjugacy of maximal tori in connected algebraic matrix groups (`StandardModel.MatrixMaximalTorusConjugacyStatement`) and the realization of based, Galois-equivariant root-datum isomorphisms by isomorphisms of groups with Galois pinning data (`GroupScheme.QuasiSplitPinnedRealizationStatement.{0}`) imply `DualIsomorphismRealizationStatement`.

The proof is `DualRealization.dualIsomorphismRealization_of_statements` from the module [`DualRealization/Assembly`](DualRealization/Assembly.md). The modules under `Langlands/Stabilization/Elliptic/DualRealization/` contain the argument:

1. [`Pinning`](DualRealization/Pinning.md): quasi-split groups have Galois pinning data over $\bar F$ with base-preserving Galois action, on a maximal $F$-torus.
2. [`Algebraicity`](DualRealization/Algebraicity.md) and [`MatrixTorus`](DualRealization/MatrixTorus.md): the conjugating matrix, corrected by an element of the target dual group through the conjugacy of maximal matrix tori, carries one embedded dual torus onto the other along a lattice isomorphism $\ell$.
3. [`Transport`](DualRealization/Transport.md), [`RootDatumEquiv`](DualRealization/RootDatumEquiv.md) and [`WeylTransport`](DualRealization/WeylTransport.md): $\ell$ matches coroots and Weyl groups, so it is the coweight map of an equivalence of root data.
4. [`BasedCorrection`](DualRealization/BasedCorrection.md) and [`Galois`](DualRealization/Galois.md): after a Weyl correction realized in the dual group, the equivalence is based and commutes with the Galois actions.
5. [`Assembly`](DualRealization/Assembly.md): the pinned realization statement gives an $F$-isomorphism $e:H\cong H'$. Conjugacy of maximal tori over $\bar F$ and the comparison clause of the dual models transfer the relation on the pinned tori to every maximal $F$-torus. This gives `TorusRealization M M' e x`.
