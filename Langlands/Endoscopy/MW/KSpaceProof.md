# Real K-space coordinates and the ordinary comparison

`Langlands.Endoscopy.MW.realKSpace` proves [RealKSpaceStatement](KSpace.md). The source of the coordinate laws is Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.11 pp. 16–17 (`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`). The following computations use the actual geometric points of the group schemes, with Galois action by precomposition.

## Fixed classes and rational points

Write $u=\pi c$ and suppress the argument $\sigma$ of a cochain. Left multiplication by $g$ turns $\theta(u)=g^{-1}u\sigma(g)$ into the twisted descent equation $g\theta(u)=u\sigma(g)$. If the origin is translated by the rational point $t$, the new action is $\operatorname{Int}(t)\theta$. The corresponding witness becomes $gt^{-1}$. In reverse, multiply on the right by $t$. The proof uses naturality of the constant point to identify $\sigma(t)$ with $t$.

If $v=b u\sigma(b)^{-1}$ and $g\theta(v)=v\sigma(g)$, then $b^{-1}g\theta(b)$ satisfies the descent equation for $u$. `fixedImage_of_same` proves this by expanding the products and cancelling. In particular the fixedness of each frame cocycle, witnessed by the corresponding origin shift, implies fixedness for every cochain with the same projected class.

`KSpace.indexClass` maps $j$ to the class of $\nabla_{ij}$ for a fixed $i$. Quotient exactness turns equality of two values into `Frame.SameImage`. The uniqueness part of `enumerate` then identifies the two indices. For surjectivity one takes a cocycle representative of the target class and applies the existence part of `enumerate`. `indexEquiv` assembles this bijection.

## Maps of spaces

`SpaceMaps.compatible` expands $\widetilde\phi_{ij}(x)=\phi_{ij}(x)t_{ij}$. Naturality follows from that of the frame and pullback of a product. Multiplicativity of $\phi_{ij}$ reduces compatibility with both actions to moving $\phi_{ij}(\theta_j(h))$ past $t_{ij}$ by `intertwine`. For descent write $u=\pi_i\nabla_{ij}(\sigma)$. Substitute the frame's inner change into the group factor and pull back $t_{ij}\theta_i(u)=u\sigma(t_{ij})$ to the test scheme. Cancelling $u^{-1}u$ gives the required twisted conjugation. Composition uses naturality on the point $t_{jk}$ followed by `compose` and associativity.

## Ordinary components

`ofOrdinary` gives every component of a [local K-group](../../Stabilization/Geometric/Frame.md) its identity twist and every pair the unit shift. With these choices the equations at the origins are identities, and the ordinary K-condition supplies the cocycles and enumeration.

Conversely, the identity twist fixes every class with witness $1$. Thus `enumerate` gives the ordinary K-condition at the chosen frame. `isK_of_member` passes it to the entire frame class. Express both frames relative to its defining representative, with changes $g$ and $h$. Their cochains differ by $b=h g^{-1}$ acting by $c\mapsto b c\sigma(b)^{-1}$. The crossed homomorphism identity is preserved by cancellation using $\sigma(\tau(b))=(\sigma\tau)(b)$. Projecting the change to the group shows that the same indices represent every class, since the witness can be multiplied by $\pi b$ or its inverse. This preserves uniqueness as well as existence.
