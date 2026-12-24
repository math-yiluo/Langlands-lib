# Independence of the base for compact-picture tests

In AGIKMS v3, §1.7, pp. 24–26 and Theorem 1.8.1, p. 27, a parameter family is used at different unitary twists. This module verifies the change of model needed when the compact picture for the family is based at one exponent and the Whittaker calculation is based at another. It applies to `WeylLift.MeromorphicFamily` and uses the flat transport identities of `ArchimedeanWallPullback`.

`rebase` keeps the operator at every exponent and its regular domain. To prove `change_tests`, take a compact-finite vector at the new base and transport it to the old base. It is still compact-finite since flat transport commutes with the maximal compact. On the target, precompose the Hilbert functional with the isometry changing from the old to the new compact picture. Its compatibility with the smooth embedding and `Wall.picture_change` give pointwise equality of the two scalar functions. This works for any property of the scalar function, including meromorphicity and the continuity tests in `RegularAt`.

The same transport of the input and the change of picture on the output preserve `Agrees`. `FromIntegral` concerns only the unchanged operators and domain. The two facts also give the change of base for `NormalizedBy`, since scalar multiplication commutes with this change and the regularity conditions on the imaginary axis are unchanged.

For a split chart, `normalizedIntegral_rebase` therefore gives `NormalizedIntegral` at any imaginary parameter $\nu$ from a single integral family and its pinned normalization `NormalizedBy` based at an arbitrary $x$. The operator of the rebased family at $\nu$ is definitionally the original operator at $\nu$.
