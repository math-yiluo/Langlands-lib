# Decay of normalized Jacquet characters of linear discrete series

`kpLinearJacquetDecay` proves `KPLinearJacquetDecayStatement`. Let $F$ be a nonarchimedean local field of characteristic zero and $\pi$ an irreducible smooth square-integrable representation of $\mathrm{GL}_r(F)$, $r>0$. Take any standard block shape $B$ of length at least two. Write $J$ for the normalized Jacquet module and $z$ for the block scalar given by a uniformizer in the first block and the identity elsewhere. Then $J$ is admissible and there are a single complex number $u$ with $|u|<1$ and a function $d$ on the Levi such that

$$\Theta_J(z^j t)=u^j d(t)$$

for every blockwise regular semisimple $t$ and every natural number $j$. The assertion uses distribution character values on open neighborhoods.

This is a consequence of the linear segment classification and the necessity argument for square integrability. For the zero module take $u=0$ and $d=0$. Otherwise `AllFieldBZ.segmentHeadSquareIntegrable` identifies the representation up to equivalence with a segment head. By `HeadJacquet.zero_of_not_dvd` all block sizes are divisible by the cuspidal rank. `divisibleBlockSegmentJacquet` then identifies $J$ with an external tensor of segment heads, whose irreducibility and scalar characters follow from `HeadJacquet.factor_scalars`.

The equivalence gives a nonzero map from the normalized Jacquet module to this tensor. `AllFieldBZ.Endpoint.strict_cut` at the first cut bounds the product of the scalar characters at $z$ strictly below one in norm. Take this product for $u$. `kpLinearValues_external` supplies admissibility and the values at $j=0$. Transport the scalar action on the tensor back along the equivalence and translate these values by $z^j$ using `BaseChange.hasCharacterValue_mul_left_of_scalar`.
