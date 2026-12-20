# Infinitesimal Schur lemma for a commuting product

`kpArchCentralScalar` proves `KPArchCentralScalarStatement`. Work on the smooth vectors of the restricted action. A bounded operator commuting with this action preserves smoothness. By the chain rule in `SmoothIntertwiner.lieDerivative_map` it commutes with the real Lie derivatives. Induction on the complex enveloping algebra gives commutation with every derived operator.

The full action preserves this subspace because each element is a product of an element of the image and one centralizing the image. For a central enveloping element the derived operator commutes with the image by adjoint covariance and `adjointEnveloping_fixes_center`. It commutes with the centralizer by the intertwiner argument. It also has a formal adjoint on the same subspace by unitarity. If the subspace is nonzero, the formal adjoint version of Schur's lemma for the irreducible full action makes the derived operator scalar there. If the smooth subspace vanishes, zero works.

Finally the integrated action maps into this smooth subspace and intertwines the left regular action on tests with the derived action there. This proves the operator identity with the scalar already chosen, independently of Haar measure.
