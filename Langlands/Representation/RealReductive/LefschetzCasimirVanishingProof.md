# Proof of Casimir vanishing of the twisted Euler–Poincaré number

`lefschetzCasimirVanishing` uses the tensor with factors `aᵢ = 1 ⊗ Yᵢ` and
`bᵢ = sᵢ aᵢ`. The enveloping algebra formula `lift_casimir` identifies its
Casimir operator on each module. Since the operator on `V` is scalar,
`casimirDifference` is the identity on `V` tensored with `c • 1 - Ω_F`. The
spectrum condition makes this endomorphism a unit. Its linear equivalence
extends to the tensor product.

`traceCasimirTensor` gives symmetry and both invariance identities required by
`equivariantWigner`. In each degree the resulting cohomology is a subsingleton,
so the endomorphism supplied by `HasTwistedEulerPoincare` is zero. Every term of
the alternating trace sum therefore vanishes.
