# The augmented boundary on lists

`Langlands.SmoothRep.Flag` uses a single ambient space to compute boundaries, including the augmentation, for the projective dimension argument. This is an internal construction of the alternating simplicial boundary. A chain with coefficients in a complex vector space $V$ is a finitely supported function from lists of vertices to $V$. The chain $[l]v$ supported at the list $l$ with value $v$ is written `single l v`. The empty list carries the augmentation term, so length one corresponds to vertices.

`On P c` says every list in the support of $c$ satisfies $P$. The induction principle `On.induction` expands $c$ into its finite sum of singletons. This permits calculations on generators while retaining a hypothesis on their indices. The linear operation `push` changes each list by a prescribed function, applies a linear map to each coefficient and adds contributions with equal output list. `cone x` prefixes $x$ to the list and leaves coefficients fixed.

The recursion `faces` gives the linear boundary `d` by

$$
d([]v)=0,\qquad d(\operatorname{cone}_x z)=z-\operatorname{cone}_x(dz).
$$

Here $[]v$ denotes the generator at the empty list. The second identity `d_cone` follows by linearity from the recursion for a nonempty list. Applying it twice cancels the two copies of $dz$, giving `dd` by induction on the list. The same recursion proves `d_push` when the change of lists applies a vertex map entry by entry. Each face is a sublist shorter by one, so `On.boundary` transfers any support condition that passes to such sublists. This allows later modules to compute in the ambient space and then restrict the differential to chains on flags.
