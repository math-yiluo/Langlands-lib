# Restricting the pinning of a preimage Levi

The normalization comparison in Mœglin–Waldspurger I.6.3 (13), p. 164, motivates the following derived reduction for a shifted chart. Its purpose is to allow the covering centralizer to map into the preimage of the Levi in the ambient simply connected cover, including when the projection of its center escapes the derived Levi.

For a `LeviMatching` on the shifted chart, `Reduction` specifies the following geometric data.

* The two derived covers share the maximal torus via a `LeviPinningSquare`. A pinning on the Levi cover uses its prescribed torus embedding, the adjoint coordinates of the chart and the indicated twist. The large pinning must be its extension. This includes the based words and the conjugating element.
* Root group parametrizations for the dual Levi satisfy the weight, generation and centralizer conditions of `WeilTorus.DualRootGroups`.
* A choice of cover for the upper group of the shifted chart has simply connected derived group. Its Lie splitting comes with rank one words for both products.

`quotient` removes the center of the dual Levi. `embedding` uses the scheme map `leviLift` into the preimage Levi. `pull` restricts the Lie splitting at the original Lie point, using perfectness of the rank one groups to put the words in the commutator subgroup, then constructs the pullback along the map of derived covers. `reduced` assembles the resulting matched pinning on the same root chart. The Lie character there is obtained from the kernel map and the smaller pairing. `reducedWords` uses the original lists with lifted rank one homomorphisms.

`relative` identifies the two relative constants. The proof rewrites the large pinning by its extension formula, applies the pullback comparison and uses naturality of the logarithmic pairing on the square. The dual quotient keeps the two Weil lifts. The Lie point, root product and semisimple parameter remain fixed. This argument concerns the normalization constant and makes no change of integration variable.

`normalized` gives value one when a realization of the reduced pinning has the same bundle as a normalized reference. `of_frobenius` instead uses a Frobenius test on the reduced pinning. These are conditional consequences. The module does not construct either of those inputs from hyperspeciality.
