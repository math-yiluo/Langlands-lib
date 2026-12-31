# Proof of the simultaneous pairing comparison

For a geometric datum with the [torus correspondence](../TransferFactor/ToralRelativeStatements.md), the rational evaluation uses the source pairing formula. The cycle comparison still requires the component maps in the orbit change.

`orbitChange` proves [OrbitChangeStatement](OrbitChange.md). For an adjoint pair of maps `ComponentMap.eval` transfers a geometric image across the pairing and removes a boundary in the dual variable. The cycle condition after the change follows from the map of complexes applied to the given dual cycle.

Apply `zParameter` to identify the kernel cochain using its projection formula and to prove its continuity and cocycle equation. The rational point of the kernel gives a geometric cycle by Galois invariance. The source cycles are supplied by `sourceInvariant` and `sourcePairing`.

Remove the boundary from the new geometric representative. Two applications of multiplicativity and three of `ComponentMap.eval` now leave the old value, the source value and the kernel value. Classical evaluation on the kernel gives $\lambda'(c)$. For the prime convention inversion reverses the product. For the renormalized convention use $\lambda_D=(\lambda')^{-1}$. Independence of the source representative and the last rational comparison follow from `sourcePairing`.
