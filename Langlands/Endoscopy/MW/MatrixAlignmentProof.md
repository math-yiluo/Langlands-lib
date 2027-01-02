# Proof of inner alignment of the dual tori

`matrixAlignment` proves `MatrixAlignmentStatement`. The endoscopic
representation $S$ and its pinned torus $B$ remain fixed throughout.

1. Apply `pinnedMatrixCoset` to conjugate the endoscopic element into the
   product of the ambient torus with the twist. Apply the inverse change
   of coordinates to the ambient representation instead. In the resulting
   torus $A_0$ conjugation by the endoscopic element is the pinned action,
   since the torus factor acts trivially there.
2. Choose a regular cocharacter $\nu$ fixed by the pinned action using
   `DiagramPinnedNormalizerProof.exists_regular_fixed_dominant`. Its image
   under $A_0$ lies in the endoscopic dual by `MatrixFixedTorus.mem_dual`.
   Indeed the image is connected, contains the identity and commutes with
   the endoscopic element. Containment on complex points gives a morphism
   into the endoscopic group through the closed embedding $S$ because the
   multiplicative group is reduced.
3. Conjugate that morphism into the pinned endoscopic torus by an
   endoscopic group element $y$ using `exists_homConjugate_of_isMaximalTorus`.
   Lift $S(y)$ to the ambient group and compose the corresponding inner
   change with the first one. Since $S(y)$ commutes with the endoscopic
   element, the resulting torus $A$ retains the pinned action, and the
   image $Z$ of $\nu$ under $A$ lies in $B$.
4. If an ambient element centralizes $Z$, it centralizes the cocharacter
   as a morphism by injectivity of the closed realization and density of
   complex points. The centralizer of a regular cocharacter is the maximal
   torus, so $Z_{\hat G}(B)\subseteq A$. As $B$ is commutative it lies in
   $A$, which gives the opposite inclusion. Now $A\cap\hat G'$ centralizes
   $B$ in $\hat G'$. A maximal torus in a connected reductive group is its
   own centralizer, proving $A\cap\hat G'=B$.

Here the letters $A$ and $B$ also denote the subgroups of matrix points
in the respective images. Closedness follows by composition with the
inner isomorphism and the closed torus inclusions.
