# Quotient integration for the diagonal torus

Let $x$ be regular with stabilizer $T$ as in [the Iwasawa decomposition](SplitMatrixTopology.md).
Let $dt$ have the same image in $G(F)$ as the prescribed stabilizer measure at $x$,
let $du$ be Haar measure on $N$, and let $d\nu_x$ be the quotient measure compatible
with the ambient Haar measure $dg$ and the stabilizer measure. For an almost everywhere
strongly measurable complex function on $T\backslash G(F)$, `cell_formula` gives

$$
 \int \phi\,d\nu_x
 =\frac{1}{dt(T\cap K)\,du(N\cap K)}
   \int_{N\times K}\phi(Tnk)\,d(du\otimes dg|_K).
$$

Here subgroup intersections mean preimages under the inclusions. The compact factor
uses the actual restriction of $dg$. The equality is in the Bochner integral convention,
with integrability for the needed changes of order proved separately.

To apply `Weighted.parabolicCell`, the proof checks that $T$ normalizes $N$ and
that $tn\in K$ forces $t\in K$ by looking at the diagonal entries of the triangular
matrix and its inverse. The cell covers the whole group by Iwasawa decomposition.
The Levi group is the stabilizer itself and the subgroup used in it is the whole
Levi. Transporting its Haar measure to the top subgroup gives a right invariant
measure by commutativity. A compatible measure on the resulting one-point quotient
has mass one by `real_univ_eq_one`, which tests the quotient identity against a
continuous compactly supported function of nonzero integral. Applying the cell
measure identity and evaluating the common stabilizer image on $K$ gives the formula.
