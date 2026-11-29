# Finitely many unit conjugacy classes of algebra homomorphisms

Let \(C\) be a commutative algebra over a field \(F\), and let \(A\) be a finite-dimensional associative \(F\)-algebra. `algebraHomFiniteConjugacy` proves that the \(F\)-algebra homomorphisms from \(C\) to \(A\) have finitely many conjugacy classes by units of \(A\) when \(C\otimes_F A\) is semisimple.

A homomorphism gives a twisted module on the vector space \(A\). The algebra \(A\) acts by left multiplication and \(C\) acts by right multiplication by the images of its elements. Since \(C\) is commutative, these commuting actions define an action of the tensor algebra. The finite list of simple factors for modules over this tensor algebra gives finitely many possible isomorphism types for these twists, since they all have dimension \(\dim_F A\).

A linear equivalence of two such modules commutes with the action of \(A\). It therefore acts by right multiplication by the image of the identity. Its inverse likewise acts by right multiplication, so the two images of the identity are inverse units. Intertwining the action of \(C\) gives conjugacy of the homomorphisms by that unit.

For \(C\) finite-dimensional, commutative and reduced in characteristic zero, its Artinian decomposition expresses \(C\otimes_F A\) as a finite product of field scalar extensions of \(A\). The semisimple scalar extension theorem applies to each factor when \(A\) is semisimple. Combining this result with bounded-dimensional reduced algebra types gives the Cartan conjugacy finiteness used in Harish-Chandra's *Admissible invariant distributions on reductive \(p\)-adic groups*, §1.3, Lemma 1.8.
