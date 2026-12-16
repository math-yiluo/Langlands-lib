# The centre surjects on components of regular centralizers

`Langlands.Ngo.RegularCentralizerComponentsStatement` formulates the assertion
for \(I_x\) in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.3,
Corollary 2.3.2, p. 32. The ground field is \(k\) and the geometric point has
values in any algebraically closed extension \(K\). The two clauses allow a
split pinning over \(k\), or a split pinning after base change to \(K\), so
the second clause also applies to forms. The characteristic bound is
`GoodCharacteristic` for the corresponding base of simple roots. Regularity
means that the dimension of \(I_x\) equals the rank of the full character
lattice of the pinned torus.

The adjoint action is specified on all affine points by `Lie.RepresentsAdjoint`.
The statement includes the assertion that the centre lies in its kernel.
For any representative \(z:Z\to G\) of the scheme-theoretic centre,
`ActionStabilizer.centerToFibre` then gives the map \(Z_K\to I_x\).
`centerToFibreComponents` applies the connected-component functor to its
underlying continuous map. Because \(K\) is algebraically closed this computes
the geometric components. The conclusion is surjectivity of this map.
No smoothness hypothesis on \(Z\) is used to define it.
