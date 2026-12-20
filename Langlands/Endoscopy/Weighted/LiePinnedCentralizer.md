# Ambient conjugation on the Lie algebra of a pinned Levi

`LiePinnedLevi.Realization` supplies a group homomorphism $f:M\to N$ with the prescribed map on pinned tori after extension of scalars. Its geometric image must lie in the centralizer of a cocharacter on the face of `LiePinnedFace`. Containment is expressed on subgroup functors, so it applies in particular on dual numbers. No assertion about the transfer factor or adjoint action is required of $f$.

For the points $s,t$ in `LiePinnedLevi.Lift`, `Lift.image` is the image of $s$ in the ambient torus. The pullback identity on the root lattice shows that it agrees with $t$ on the included characters. The cocharacter centralizer has tangent space the sum of the ambient weight spaces with pairing zero, by `tangentSubmodule_centralizer_eq_weightRegion`. On each nonzero such space `IsFace.weight_mem_range` gives equality of the scalars acting through these two points. `Lift.adjoint_eq` therefore gives equality on the entire tangent space.

`Realization.adjoint_target` applies this to $df(X)$ and uses naturality of the adjoint action under $f$. `Realization.map_action` transfers the result through the base change equivalence of Lie kernels, giving
$$
df(\operatorname{Ad}(s)X)=\operatorname{Ad}(t)df(X)
$$
on all geometric Lie vectors, using the pinned inclusions on both points.
