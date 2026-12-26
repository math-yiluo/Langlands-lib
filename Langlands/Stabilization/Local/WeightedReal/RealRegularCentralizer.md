# Centralizers at common strongly regular points

This is the algebraic part of `RealRegularStatement` for the condition
\(M_\gamma=G_\gamma\) of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), V.1.3, p. 475. In left coordinates
write the embedding as \(p\mapsto m(p)z\) and the Levi automorphism as
\(\beta\). There are no Haar measures in this comparison.

1. `regularModel_conj` uses `adjointAt_conj`. The inverse inner isomorphism
   transports the preserved Borel pair over the algebraic closure and the
   full fixed subgroup over the ground field. The same group scheme thus
   models the centralizer at the conjugate point.
2. `invariantDefining` adapts the invariant cocharacter argument of
   `SimultaneousTransfer.LeviCentralizer` to `MW.LeviSpace`. The restriction
   of the automorphism at \(z\) to the parabolic, and its inverse, preserve
   the range of the parabolic inclusion. Functoriality of dynamic parabolics
   therefore preserves the defining condition along the orbit of a central
   cocharacter of the Levi. The orbit is periodic by finite geometric outer
   order. In the split component, sum one period. The sum is invariant and
   defines the same parabolic by `LeviCentralizerProof.sum_parabolic`. Its
   centralizer in the ambient group is the Levi.
3. The invariant central cocharacter is fixed by the adjoint at \(m(p)z\),
   hence factors through its centralizer. This centralizer is commutative
   by strong regularity, so centralizes the cocharacter and lies in the
   Levi on every test scheme. Factoring its inclusion through \(m\) yields
   a model of the Levi fixed subgroup by the adjoint restriction square and
   cancellation of the monomorphism \(m\). Both neutral centralizers now
   use the same identity component.
4. `inclusion_conj` intertwines the two twisted conjugations, including the
   translation by \(z\). Apply the preceding steps to each conjugate to get
   `realEquisingular_of_ambientRegular`.
