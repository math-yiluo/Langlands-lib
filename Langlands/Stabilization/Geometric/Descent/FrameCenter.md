# Transporting the central torus across a frame

`CentralTorus.ofComponent` starts with an induced torus $W$ and a closed
central embedding $m:W\to A_k$ into a single component of a multiple
group over a field of characteristic zero. It equips the same torus with
closed central embeddings in all components, compatible with every
frame in the given class. The embedding at $k$ is $m$ by
`CentralTorus.ofComponent_embed`. This construction is derived from the
frame and central data of Arthur, *A stable trace formula I. General
expansions*, §§1 and 4, pp. 15–19 and 51–53.

For a frame $f$, consider $\psi_{ik}m$ over an algebraic closure. On
points of a test scheme over the closure, the isomorphism $\psi_{ik}$
sends central elements to central elements. The inner conjugation in
`Frame.inner` therefore has no effect on this composite. The auxiliary
lemma `LocalGroupIso.compatible_precomp` turns invariance on the image
of $m$ into the descent square for the composite. It uses naturality of
the base change comparison and evaluates the square after pullback on
test points. The ambient isomorphism need not descend.

`Frame.exists_transport` applies Galois descent of affine group
homomorphisms. The descended map is closed and central by reflection
along the faithfully flat extension. Evaluating it on any test scheme
with a point of the cover recovers $\psi_{ik}m$, by the point comparison
`comp_eq_of_baseChange_precomp`.

The frame composition law gives compatibility for the chosen frame.
Inner changes of the frame act trivially on these images, so compatibility
holds for every frame in the class. Finally, $\psi_{kk}$ is an idempotent
isomorphism and hence the identity. The equality at $k$ descends by
faithfulness of pullback (`hom_ext_bar`).
