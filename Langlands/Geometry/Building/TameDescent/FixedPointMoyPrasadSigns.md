# The sign factors in the fixed-point comparison of Moy–Prasad groups

Suppose the concave Moy–Prasad group has the sign product from
`DepthMoyPrasadProductStatement`. In the notation of KP Proposition 12.8.5,
write \(c_0=\operatorname{Int}(h)^{-1}\circ c\). Choose a generic cocharacter
\(\nu\) of the lower split torus. The cocharacter \(q\circ\nu\) of the upper
split torus is generic because each upper root restricts to a lower root and
the pairings agree. `FixedPointMoyPrasadReverseOfSignsStatement` expresses the
following reduction. If the preimages under \(c_0\) of the two filtered sign
spans and the upper torus term lie in \(G(K)_{x,f}\), then
\(c^{-1}(hH(K)_{y,F_f}h^{-1})\subseteq G(K)_{x,f}\).

Lean places the two sign spans in the unfiltered dynamic unipotent groups by
the positive pairing of each root. The upper torus term lies in the dynamic
Levi because it centralizes the full upper split torus.
`RationalPoint.factors_fixed_of_oppositeProduct` uses the injectivity of
opposite-unipotent times parabolic multiplication, then the uniqueness of
Levi times unipotent multiplication within the parabolic. Functoriality of
dynamic subgroups keeps each unfiltered factor in its subgroup under any
endomorphism fixing the cocharacter. Therefore an element of the sign
product fixed by the endomorphism has fixed factors.

The proof applies this argument to each conjugated automorphism of the upper
group. These automorphisms fix the cocharacter through the lower torus square
and the fixed-point representation. The three fixed factors lift through
\(c_0\) by the representation, and injectivity on rational points identifies
the product of their lifts with the original lower point. Each lift satisfies
the corresponding subgroup inclusion.

The reduction implements the passage to the fixed factors in Kaletha and
Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition 12.8.5 and
its proof, printed pp. 462–463 (PDF pp. 493–494). The sign product is the one
from Proposition 7.3.12 and Lemma 7.3.16, printed pp. 250–252 (PDF pp. 281–283).
