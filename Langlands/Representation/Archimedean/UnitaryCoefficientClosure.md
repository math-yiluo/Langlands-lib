# Coefficient closure of irreducible unitary actions

`mem_coefficientClosure_of_irreducible` gives the matrix-coefficient form of the density argument in Knapp's Lemma 8.3. In the finite Hilbert product indexed by a coefficient relation, take the closed span of the diagonal orbit of the input tuple. Its orthogonal projection commutes with the diagonal group action. Each entry of the projection therefore commutes with the original action and is scalar by `exists_eq_scalar_of_unitary_commute`. The projection consequently commutes with the diagonal action of every bounded operator. The output functional of the relation vanishes on the closed orbit span and thus on the image of the input tuple under every bounded operator.

Source `knapp-1986-representation-theory-semisimple-groups`, *Representation Theory of Semisimple Groups*, Lemma 8.3, printed p. 206 (PDF p. 220), SHA-256 `a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`.
