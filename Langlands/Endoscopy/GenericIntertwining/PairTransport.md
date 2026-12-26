# Signed transport from isomorphisms of Weil–Deligne pairs

This supplies a parameter criterion for the scalar transport used in the classical inversion product in the reduction of AGIKMS v3, Theorem 1.8.1 and §§2.1–2.3.

`signedExchange` forms a pair on the ground field for signed indices on **different underlying blocks**, \(i.1 \ne j.1\). Two signs on the same block do not give an exchange summand. It sorts the underlying indices and chooses the exchange summand using the exclusive or of the signs. In increasing order it takes the dual when the first sign is negative. In decreasing order it takes the dual when the second sign is positive. `signedTensor` and `signedSecond` give the two constituents for a single signed block. All tensor constituents defined over extensions are first induced to the ground field.

Under the same distinct-block hypothesis, `exchange_value` identifies the complex value of the table entry \(W(i,j)\) with the Euler factor of the signed exchange pair at one. `residual_value` identifies \(D(i)\) with the product of the two signed block factors there. The proofs apply induction of Euler denominators to both the original pair and its dual. Frobenius independence on the inertia-fixed monodromy kernel allows one common geometric Frobenius for the ground-field factors.

`transport_of_equiv` deduces the scalar transport from isomorphisms of those ground-field pairs by invariance of the Euler factor. `transport_of_positive` requires only the two exchange choices for each increasing pair with positive first sign, and the two constituents for each positive block. Reversing both signs commutes with the signed permutation and dualizes the exchange parameter. For a block, reversing the sign dualizes each constituent. Bidual evaluation intertwines monodromy because the two negative transposes cancel. Dualizing the given isomorphisms therefore supplies the remaining orientations.

The parameter isomorphisms are inputs. The result does not infer them from invariance of an inducing representation under a Weyl element.
