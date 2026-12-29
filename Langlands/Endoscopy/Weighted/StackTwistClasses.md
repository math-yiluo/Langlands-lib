# Twisting the geometric fibre of a stack

`CoarseClasses.ofStack` constructs the coarse class data for a
Deligne–Mumford stack with quasi-compact diagonal and coarse scheme $X$
over a field $k$. The objects belong to the geometric fibre over $\bar k$.
The map on objects is evaluation of the coarse map, and its target is
$X(\bar k)$. The bijection on geometric classes follows from the definition
of a coarse space via `class_map` in `DMComparisonProof`. The diagonal
hypothesis allows `geometricInertia` to give finite endomorphism sets.

`CoarseClasses.along` transports the data along an equivalence from any
other presentation. Essential surjectivity gives lifts of the coarse
points, fullness and faithfulness give the isomorphism test, and
faithfulness alone transports finiteness of endomorphisms. To transport a
map of coarse points, `along_obj` requires isomorphisms comparing the two
endofunctors on each object. These need no coherence because the coarse
map is constant on isomorphism classes.

Now let $k$ be finite and suppose a `GeometricStackAction` induces the
given scheme action. Write $\sigma$ for geometric Frobenius. The functor
`stackTwist` applies Frobenius in degree one followed by translation by
$\sigma(p)^{-1}$ for a geometric group element $p$. The proof of
`stackTwist_point` uses the restriction isomorphism of the action and
`class_frobenius` from `DMComparisonProof` to identify the first step with
Frobenius on $X(\bar k)$. Equivariance then gives
$x\mapsto\sigma(p)^{-1}\cdot\sigma(x)$, the permutation used in
`SchemeOrbitExpansion`. The theorem `stackTwist_along` transports this
formula to a further presentation given an equivalence intertwining the
twists up to objectwise isomorphism.
