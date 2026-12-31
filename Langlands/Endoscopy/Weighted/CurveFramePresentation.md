# Adelic presentation of geometric Picard points

Let $X$ be a smooth separated curve over a perfect field $k$ with integral
Noetherian geometric curve $Y=X_{\bar k}$. Fix coordinates at all closed
points of $X$. Take a commutative group scheme $J$ over $X$ with a smooth
affine pullback $H$ to $Y$ and an `UnframedPicardRepresentation` $P$.
For the generic point $\eta$ of $Y$, family discs $D_x$ and punctures $K_x$,
write $A$ for the subgroup of $\prod_x H(K_x)$ whose entries extend over
$D_x$ for almost all $x$.

`CurveFrame.classMap` is the homomorphism from $A$ to the geometric points
of the group of $P$ that assigns to a transition family the class of its
glued torsor. `classMap_eq` identifies its value using **any** torsor with
these transitions. `classMap_ker` gives

$$\ker(\mathrm{classMap}) =
\mathrm{im}(H(\eta)\to A)\,\mathrm{im}\left(\prod_x H(D_x)\to A\right).$$

If the generic fibre of $H$ is a torus, `classMap_surjective` proves that
the class map is onto.

The construction specializes the transition homomorphism of
`AdelicPicardClass` using `CurveFrame.extend` and `CurveFrame.glue`.
A generic section of a locally finite type target spreads to an open whose
complement lies over finitely many closed places. All other discs lie over
this open, and the spread agrees on each puncture with the restriction
through $\eta$. Thus rational elements belong to $A$, and the kernel
formula for arbitrary tuples gives the displayed equality inside $A$.

For surjectivity, take a generic section of the torsor by the geometric
function field torus theorem, and a section on each family disc by
`CurveFrame.disc_section`. The difference of the given disc frame and the
spread generic section is integral wherever the latter exists. Its
restriction is the prescribed transition by naturality of the torsor
difference. Hence every torsor is represented in $A$, and the result
follows from the geometric classification of Picard points.
