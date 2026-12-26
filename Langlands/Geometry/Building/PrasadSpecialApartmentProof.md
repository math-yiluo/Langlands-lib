# Connected transport and common split tori

`Langlands.Geometry.Building.prasadSpecialApartment` proves
`PrasadSpecialApartmentStatement`. We use the first apartment chart $U$ over
$K$, the second chart $tU$ and the fixed locus $Y$ in the same reduced
building. Write $X=U\cap tU$. The image of the nonempty subset $\Omega$
lies in $X$.

## Making the transporter rational

`prasadUnramifiedStableChambers` supplies a regular point of a stable
chamber for each chart, with the second action written in the first chart
using $t^{-1}\sigma(t)$. By `prasadUnramifiedTransporter` there is a point
$r_0$ in the zero subgroup that fixes $X$ pointwise, with $t^{-1}r_0$ in
the source normalizer and

$$
 r_0^{-1}\sigma(r_0)\in L=G(K)^0\cap\operatorname{Fix}(U).
$$

Here the chart torus is literally the base change of $T$, so its centralizer
functor satisfies the comparison in `prasadApartmentCoset`. That theorem
gives $u\in L$ for which $r=r_0u$ is the image of $g\in G(F)$. The private
lemma `correct` uses `pointwiseFixer_apartment_le_centralizerPoints` to see
that $u$ lies in the normalizer. Thus $t^{-1}r$ normalizes $T_K$, and
$rU=tU$ by normalizer equivariance of the apartment map. The point $r$
still belongs to the zero subgroup and fixes $X$ pointwise. Composing the
normalizing automorphism with the isomorphism induced by $t$ gives the
claimed conjugation square. Coefficient conjugation fixes $r$, hence
`fixed_image` gives $r(U\cap Y)=tU\cap Y$.

## Which fixer occurs

`withModel` uses `prasadStableSubset` to choose a descended model $M$
with recovery of the full model and the relative identity component after
unramified base change. The neutral integral points are the inverse image
of the intersection of the Moy–Prasad groups at depth zero on $\Omega$.
Upstairs this intersection is $G(K)^0$ intersected with the pointwise
fixer of the image of $\Omega$, so it contains $r$. This places $g$ in
$M^\circ(\mathcal O_F)$.

For the connected-fixer convention compare Bruhat–Tits II, §§5.2.4–6
and 5.2.8–11 (pp. 164–166), and Haines–Rapoport, *On parahoric subgroups*,
Proposition 3 and Remark 4. The simply connected case in §5.2.9 permits
an identification with point stabilizers there. For the connected reductive
group here, the character-valuation kernel intersected with a point fixer
will serve only as a bounded group in the argument below.

## Centralization

Let $j:R\to G$ be a map from a split $F$-torus factoring through both
inclusions. After extension, use $e^{-1}$ to express the second
factorization through the conjugate of the first torus by $t$. Thus
$j_K(R(K))$ preserves each apartment and their intersection (`common_image`).
For $y\in X$ and $s\in j_K(R(K))$ we have $s^{-1}y\in X$. Consequently
$srs^{-1}$ fixes $y$. It belongs to the character-valuation kernel by
normality and the inclusion of the zero subgroup in that kernel.

In `commute_of_fixes`, boundedness of `B.oneStabilizer y` follows from
`MaximalUnramified.oneStabilizerBounded_of_centralizer_of_zeroRootFiltration`
using the centralizer and root filtration bounds. In split coordinates the
conjugates in particular are bounded on the grid of powers of the base
uniformizer. `BoundedTorusOrbits.commute_of_bounded_conjugation_grid`
therefore gives commutation with every point of the split torus over $K$.
By naturality and injectivity of scalar extension this gives commutation
on $F$-points. Since $F$ is infinite, `mem_centralizerPoints_of_forall_commute`
from `LeviSharpTransport` upgrades it to the equality of morphisms. The
choice of $g$ preceded the choice of $j$, so the conclusion holds for all
such tori simultaneously.
