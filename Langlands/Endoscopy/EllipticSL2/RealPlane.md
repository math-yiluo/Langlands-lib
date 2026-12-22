# Plane measure for an elliptic orbit over the reals

For $d<0$ and $g\in\mathrm{SL}_2(\mathbb R)$ let $(A,Y)$ be the first row of
$$
g^{-1}\begin{pmatrix}0&1\\d&0\end{pmatrix}g.
$$
Here $Y=g_{22}^2-dg_{12}^2>0$. The coordinates `RealPlane.coord d g` are $(A,\log Y)$. They come from the matrix model of the elliptic torus in Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, (2.2.1). This calculation derives a measure formula for the orbital integrals in (2.5.1).

`map_coord` shows that the image of any Haar measure $\mu$ on the real special linear group is `scale μ hd` times Lebesgue measure on the plane, where `hd` is the proof that $d<0$. The multiplier is strictly positive. `integrable_coord_iff` and `integral_coord` give the associated formulas for continuous complex functions.

The proof recovers the two column norms from $Y$ and $(A^2-d)/Y$ using the determinant identity. Properness of the norm form and of the column map then gives `coord_proper`, hence local finiteness of the image measure. Right multiplication by the diagonal matrix with entries $e^{-t/2}, e^{t/2}$ translates the logarithmic height by $t$ and preserves $A$. Right multiplication by a lower unipotent of parameter $s$ preserves the height and adds $sY$ to $A$. Thus translating $A$ by $a$ has the same effect on the unipotent average as translating $s$ by $a/Y$ for each fixed $g$. The lemma `integral_eq_of_lowerUnipotent_average_eq` turns this equality of averages into equality of the group integrals. Compactly supported continuous tests determine the image measure, so it is invariant under all translations. It is nonzero, and uniqueness of Haar measure gives the result.
