# Integral binary actions at a geometrically conjugate toral point

Let $K$ be the separable closure of the local field $F$. Choose a test pinning and a lift of a Weyl word carrying a simple root to $j$, with representative preserving the geometric Lie lattice. The binary homomorphism at $j$ of `RootBinaryTransport` takes values in the sections of the group over $K$. The homomorphism `Facet.TestPinning.movedHom` views these as coefficient points of the original group and conjugates them by a point $g$ over $K$. The corresponding Lie equivalence `GeometricLie.movedLie` is the kernel comparison followed by the adjoint action of $g$.

Assume $g$ preserves the lattice. For an integral local Levi and $2\ne 0$ in $K$, the upper and lower one-parameter subgroups preserve the lattice at every integral argument. Indeed, the simple subgroups have this property by `simpleHom_integral`, and conjugation by each of the Weyl representative and $g$ preserves the property. The same two conjugations preserve primitivity of the positive simple vector, by compatibility of the kernel comparison with adjoint action.

Suppose that $g$ carries the toral tangent with coordinates $Z$ to the extension of a rational Lie vector $z$. Let $d\in F$ map to the root value at $j$. Write $x,y$ for the images of the upper and lower tangent vectors under `movedLie`, and $U(t),L(t)$ for the corresponding group elements under `movedHom`. Identifying $z,d$ with their extensions, `movedHom_actions` gives

$$
\operatorname{Ad}(U(t)^{-1})z=z+tdx,\qquad
\operatorname{Ad}(L(t)^{-1})z=z-t d y.
$$

The proof transports the two identities of `RootLift.upper_action` and `RootLift.lower_action`. The kernel comparison intertwines adjoint actions, and the inverse conjugate acts on the conjugated vector by conjugating the result of the inverse action. Linearity gives the displayed displacements.

Under transversality at the indexed root, unit values on Levi roots, and $2\ne 0$ in $K$, `movedHom_linked` proves `LinkedLines` for $x,y$. Apply `LinkedLines.of_transverse` to the Lie equivalence using the two opposite weights, primitivity of $x$, nonvanishing of the original upper vector and the double bracket identity. In particular the two lines are Galois stable, with $[[x,y],x]=2x$. This calculation assumes the given conjugating element and toral tangent.
