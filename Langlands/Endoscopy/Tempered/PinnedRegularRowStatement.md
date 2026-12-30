# A rational regular row on the pinned endoscopic torus

`Langlands.Endoscopy.Tempered.PinnedRegularRowStatement` is a derived
existence result for the transfer calculation in AGIKMS, Appendix D.4,
p. 189, and the evaluation on a related pair in D.5, p. 190. It supplies
a starting pair for the relative normalization of ordinary transfer
factors. The paper uses transfer and related elements in these passages.
The particular construction on a pinned torus belongs to the formalization.

Let $F$ be a nonarchimedean local field of characteristic zero, $K$ an
algebraic closure of characteristic zero, both in `Type 0`, and $G,H$
affine group schemes locally of finite type over $F$. Fix an ordinary
context $C$ with both ambient groups equal to $G$ and endoscopic group
$H$. There is a rational tangent $v$ to the pinned torus of $H$ whose
image $y$ in the Lie algebra of $H$ belongs to `C.Rows`. Thus over $K$,
after conjugation into the pinned torus and transport by the pinned
cocharacter identification, every root of $G$ has nonzero differential
on the resulting vector.

For every system $E$ with `OrdinaryGeometry C E` and `OrdinaryFinite K E`,
there is an `OrdinaryRow K E` at this same $y$. If the twist acts identically
on $G(K)$ and `C.HasPinnedDualGroups` holds, its finite list of rational
image representatives is nonempty, and **every** $y'$ in `E.rows` has
some $x$ with `E.image y' x`. The finiteness condition supplies the
transversals. It allows an empty image transversal in isolation.
