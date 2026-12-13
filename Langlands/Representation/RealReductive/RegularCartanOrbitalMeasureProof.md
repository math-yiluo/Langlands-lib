# Orbital measure in parabolic coordinates

`regularCartanOrbitalMeasure` proves `RegularCartanOrbitalMeasureStatement`.
This is the measure comparison needed for descent to the elliptic Levi in the
regular orbital integral estimate of Wallach, *Real Reductive Groups I*, §7.4.1, printed pp. 243–244.
It uses the actual centralizer $Z$ of the regular element $\gamma$ in ${}^0G$.

Write $A_0$ for the image of the split slice under exponentiation. The slice
belongs to the split zero part by definition. In the Levi slice coordinates the
map onto $A_0$ is the inclusion of the second factor, hence a closed embedding.
It commutes with the Levi slice, so $A_0\le Z$.

The centralizer normalizes the Cartan subgroup by the fixed algebra result of
`InnerTypeRegularCartanProof`. Let $T$ denote the compact elliptic Cartan in
${}^0L$. For $z\in Z$ write $z^{-1}=wta$ using a representative $w$ of the
finite Cartan Weyl group, $t\in T$ and $a\in A_0$, identifying Levi elements
with their images. Then $az=t^{-1}w^{-1}$. Intersecting the finite union of
these compact translates with the closed subgroup $Z$ gives a compact set
surjecting onto $A_0\backslash Z$.

The parabolic integration formula and the product measure on the Levi slice
express the ambient Haar measure as $c_0$ times the pushforward of Haar product
in the variables $(m,a,n,k)$ under multiplication, for $0<c_0<\infty$.
Use a continuous normalizing function for $A_0$ to integrate the lift of an
indicator of a measurable set in $A_0\backslash {}^0G$. Commuting $a$ past $m$
leaves the indicator unchanged and integrating the normalizing function over
$a$ gives one. Thus the product in $(m,n,k)$ pushes forward on that quotient
to $c_0^{-1}$ times its compatible measure.

Finally the projection to $Z\backslash {}^0G$ sends the compatible measure
to $d$ times the given orbital quotient measure, where $d$ is the total mass
of the compatible measure on $A_0\backslash Z$. Compactness and nonvanishing
give $0<d<\infty$. The asserted multiplier for the product pushforward is
therefore $d^{-1}c_0$.
