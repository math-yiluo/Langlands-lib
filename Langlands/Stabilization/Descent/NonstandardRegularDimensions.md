# The regular exponents in the homothety argument

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
VI.5.7, p. 700, use the product formula for a rational homothety both
on the discriminant and on the Lie measure of the regular centralizer.
`NonstandardRegularDimensionsStatement` is a derived justification for
using fixed exponents in these two applications.

Let $A$ be a group with diagram pinning over a field $F$ of
characteristic zero, with splitting field extension $K$. For a regular
toral Lie point $X$ over $K$ and any $F$-rational Lie element $Y$ in
its stable toral class, write $\mathfrak z_Y=\ker(\operatorname{ad}Y)$.
With $I$ indexing all signed absolute roots, the assertions are

$$
  D(Y)_K=\prod_{i\in I} X(\alpha_i),\qquad
  \dim_F(\mathfrak a/\mathfrak z_Y)=|I|,\qquad
  \dim_F\mathfrak z_Y+|I|=\dim_F\mathfrak a.
$$

Here $\mathfrak a$ is the Lie algebra of the group. The discriminant
is the determinant induced on the quotient by the kernel, before any
absolute value or square root. The equality concerns the image under
the field embedding into $K$. It is conditional on membership in the
class and does not require an existence theorem for rational points.

For a number field and each local pin $P$ equipped with a
`TorusExtension` from the global pin $A$, `RegularDimensions` holds
with $k=\dim_F\mathfrak a-|I|$ and $d=|I|$. These are the centralizer
and quotient dimensions, respectively. Only the ambient group
isomorphism and the root index bijection of the extension are needed.
Consequently one can use the same $k,d$ at every place appearing in
a presentation with that global pin on the second side.
