# Extending the Weil comparison to rational morphisms

For a finite free module $V$ over a domain $O$, an isomorphism $e:V^*\simeq N$ and a field $L$ over $O$, `extendDualLift` is the composite

$$
(L\otimes_O V)^*\simeq L\otimes_O V^*
  \xrightarrow{1\otimes e} L\otimes_O N.
$$

It sends the extension of a functional $l$ to $1\otimes e(l)$. This follows by evaluating the dual base change comparison on pure tensors. For the fraction field, localization of $V^*$ gives `exists_scaled_dual`. Every functional on the scalar extension becomes the extension of an integral functional after multiplication by a unit of $L$. Clearing this denominator and cancelling proves `extendDualLift_comp`, which extends a relation between precomposition on $V^*$ and an endomorphism of $N$.

The `VirtualDieudonne.pull` lemmas derive additivity, rational homogeneity and reversed composition from the rational tower functor and rational Dieudonné realization. On an integral homomorphism, the pull is the base change of the integral map. Applying the preceding construction to the Witt ring and `weilDualLift` now gives `VirtualDatum.weilDualLift_rational`. On a pure tensor, move its rational scalar outside both sides and use `weilDualLift_comp` for the integral endomorphism. Additivity gives the assertion for arbitrary rational endomorphisms.

This is the rational comparison needed to transport the last clause of `IsVirtualFrame` while retaining its integral denominator condition.
