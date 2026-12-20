# Detecting derived Weil maps by two cohomology groups

`weilExtVanishing` proves `WeilExtVanishingStatement` using the two
adjunctions behind the internal Hom argument of Beilinson, Bernstein and
Deligne, *Faisceaux pervers*, Astérisque 100 (1982), Proposition 5.1.15,
p. 129.

For the structure morphism $a$, the constant unit is the pullback of
the unit at the point. Hence maps from it to $N$ correspond to maps
from the unit to $Ra_*N$. The two fixed-vector assumptions apply to
the cohomology of this direct image by definition. `weilPointVanishing`
kills all those maps in the derived Weil category.

For separated $X$, apply the tensor and internal Hom adjunction in the
ambient derived category. The unit comparison and left unitor identify
$K$ with the tensor of the constant unit and $K$. The comparison for the
internal Hom carries the adjoint map to a map from the constant unit
to `weilHom K M`. The first part makes this map zero. Cancellation of
the comparison isomorphism and injectivity of the adjunction bijection
then give vanishing of the original map.

For target $M[i]$, `weilWeightGE_shift` gives lower bound $w+i$.
By `tensorWeights` the internal Hom has no nonzero Frobenius fixed
vectors in cohomological degree $j$ whenever $v<w+i+j$. The given gap
implies this inequality for both $j=0$ and $j=-1$.
