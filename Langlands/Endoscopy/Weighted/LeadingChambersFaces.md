# Relative spaces and chambers of embedded faces

These constructions supply the changes of chamber coordinates needed for the section faces in `LeadingFan.Charts`. They use `EmbeddedChambers.equiv` from `LeadingChambersLabels`, the chamber extension lemmas in `GMFamiliesFaces` and the definition of `Inherited.Parabolic.FaceChambers`.

## Padding and projection

Let $f:E\to E'$ be a linear isometric embedding of finite-dimensional real inner product spaces. Put $K=(\operatorname{range} f)^\perp$ and $A=f(a)+K$ for a subspace $a$ of $E$. Mapping both the roots $R$ and a face $F$ by $f$ commutes with taking Levi roots, by injectivity and compatibility with negation. For $x\in a$, $z\in K$, the vector $f(x)+z$ lies in the new face space precisely when $x$ lies in the original one. Indeed, each embedded Levi root pairs with this vector as its preimage pairs with $x$.

In particular $K$ belongs to the new face space. A vector $f(x)+z$ in the orthogonal complement of that space is perpendicular to $z$ itself, so $z=0$. This proves surjectivity of the isometry of the relative spaces, obtained by restricting $f$ to $a\cap\operatorname{faceSpace}(R,a,F)^\perp$. The orthogonal projection of $f(x)$ onto the new relative space is the image of the old projection because the residual is orthogonal to every vector of the new space. This is `EmbeddedChambers.exists_relative`.

`incidentEquiv` restricts the chamber equivalence by inclusion of the face. With the relative isometry, this gives `FaceChambers.exists_embedded`. Its height coordinates are the images of the original height coordinates.

## A refinement inside a Levi

Suppose $R$ is a root set, $Q$ a face on $a$, and $S_0$ a subset of $R_Q=\operatorname{leviRoots}(R,Q)$. The chambers containing $Q\cup S_0$ correspond to the chambers of $R_Q$ containing $S_0$. `refinementEquiv` intersects with $R_Q$ in one direction and adjoins $Q$ in the other, using `union_mem_parabolics` and the two union and intersection identities.

Taking Levi roots at $Q\cup S_0$ is the same as taking Levi roots at $S_0$ inside $R_Q$, by `GMFamily.leviRoots_union`. Thus the face spaces agree. `FaceChambers.exists_refined` retains the height coordinates and transports the isometry along the equality of spaces. Adjoining $Q$ to its chamber returns the original chamber.
