# The centre meets every component of a regular Lie stabilizer

`Langlands.Ngo.regularCentralizerComponents` proves
[`RegularCentralizerComponentsStatement`](RegularCentralizerComponents.md),
the assertion for \(I_x\) in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, Corollary 2.3.2. For every geometric regular point \(x\) over \(K\), the
canonical map \(Z_K\to I_x\) induces a surjection on connected components.

## From connected families to components

The auxiliary lemma `regularElementCentralizer` works over an algebraically
closed field with a split pinning in `GoodCharacteristic`. Let \(i:H\to G\)
represent the centralizer of a Lie element \(X\), let \(z:Z\to G\) represent
the scheme-theoretic centre and suppose \(i\circ f=z\). The pinning gives
smoothness of \(G\). By `Lie.elementCentralizer_isClosedRepresentable` the
centralizer has a closed representative. Transporting closedness to \(i\)
shows that \(H\) is locally of finite type.

Suppose \(\dim H\) equals the rank of the character lattice of the pinned
torus. Then [`regularCentralizerPaths`](RegularCentralizerPathsProof.md)
joins each rational centralizer point to a central point by a finite chain
of connected families in the centralizer. Since the range of \(i\circ f\)
is the centre, these endpoints lie in the range required by
[`SubgroupFunctor.connectedFamilies`](../GroupScheme/ConnectedFamiliesProof.md).
That criterion uses a rational point in each component of \(H\) and lifts the
chain to \(H\), placing a point of \(f(Z)\) in the same component. This proves
surjectivity on components without assuming smoothness of \(Z\).

## Applying the lemma to the canonical map

`Lie.adjointElementStabilizer` first gives `center G ≤ b.kernel` for the
supplied adjoint action, independently of the pinning and regularity.
Using `Lie.vectorPoints`, write the geometric point \(x\) in Lie coordinates.
The second part of the same theorem identifies the fibre inclusion
\(i_x:I_x\to G_K\) as a representative of the Lie-element centralizer in
\(G_K\). For any given centre representative \(z\),
`IsSchemeTheoreticCenter.baseChange` identifies \(z_K\) as a centre
representative for \(G_K\). The identity `centerToFibre_comp` gives
\(i_x\circ\operatorname{centerToFibre}=z_K\). Thus the map on components
in the lemma is exactly `centerToFibreComponents`.

A pinning over \(K\) now gives the conclusion directly. For a pinning over
\(k\), extend it by `SplitPinning.baseChangeField`. The root datum equivalence
preserves each root height by `RootDatumNegation.height_map`, hence also the
finite supremum defining `coxeterBound`. Since the field characteristic is
unchanged, `goodCharacteristic_baseChangeField` transfers the bound. The
integral equivalence of character lattices gives `rank_baseChangeField`, so
the same dimension equality for \(I_x\) supplies regularity over \(K\).
